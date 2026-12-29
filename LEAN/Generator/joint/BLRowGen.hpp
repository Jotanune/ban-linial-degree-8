// Row-cover generator. Every emitted instruction is checked by BLRows.lean.
#pragma once
#include "P10Search.hpp"
#include <cassert>
#include <vector>
namespace p10 {
struct Cover {
    std::vector<uint32_t> code;
    std::vector<Row> children;
};
class RowMaker {
    const State &g;
    const Test &t;
    Cover out;
    void rec(int z,int d,Mask w,Mask lo,Mask hi){
        if(pc(lo)+d>8 || pc(lo&w)+d>3)return;
        if(pc(lo)+d==8)hi=lo;
        if(pc(lo&w)+d==3)hi=(hi&~w)|lo;
        if(t.chosen.kind==Kind::unite&&pc(hi&~w)<5)return;
        int best=0;
        Mask arg=0, hot=0;
        for(Mask u=lo;;u=(u-1)&lo){
            int gap=t.sup[u]-pc(u);
            Mask s=t.argA[u];
            if(gap<0){out.code.push_back(4*s+3);return;}
            if(gap==0&&pc((hi^lo)&s)>best){
                best=pc((hi^lo)&s);arg=4*s+3;
            }
            if(!u)break;
        }
        Mask ext=g.all()^hi;
        int cool=999;
        for(Mask u=hi;;u=(u-1)&hi){
            int gap=d+pc(u)-t.sub[z][u|ext];
            Mask s=t.argL[z][u|ext];
            if(gap<0){out.code.push_back(4*s+2);return;}
            if(gap==0&&pc((hi^lo)&s)>best){
                best=pc((hi^lo)&s);arg=4*s+2;
            }
            if(gap>0&&gap<pc((hi^lo)&s)&&gap<cool){hot=(hi^lo)&s;cool=gap;}
            if(!u)break;
        }
        if(lo==hi){out.code.push_back(0);out.children.push_back({z,d,lo});return;}
        if(best>0){
            out.code.push_back(arg);Mask s=arg/4;
            if(arg%4==2)rec(z,d,w,lo|(s&hi),hi);
            else rec(z,d,w,lo,(hi&~s)|lo);
            return;
        }
        int i=std::countr_zero(hot?hot:(hi^lo));
        out.code.push_back(4*i+1);
        rec(z,d,w,lo,hi^bit(i));
        rec(z,d,w,lo|bit(i),hi);
    }
public:
    RowMaker(const State& g_,const Test& t_):g(g_),t(t_){}
    Cover make(){
        for(int z=0;z<2;z++)if(t.chosen.enabled(z)){
            Mask w=t.chosen.part(z,g.all());
            for(int d=std::max(0,t.L[z][0]);d<=3;d++)
                rec(z,d,w,0,t.positive[z]);
        }
        if(out.children.size()!=t.rows.size())throw std::runtime_error("row count mismatch");
        for(auto r:out.children)if(std::find(t.rows.begin(),t.rows.end(),r)==t.rows.end())
            throw std::runtime_error("row generator mismatch");
        return std::move(out);
    }
};
inline Cover coverRows(const State& g,const Test& t){return RowMaker(g,t).make();}
} // namespace p10
