// Contraste adicional de la raiz de P86 sin usar P84.
// La exclusion de una tercera punta requiere P85.
#define main audit83_cli
#include "audit83.cpp"
#undef main
int main(){
    Data g;
    g.init(86,1,0,false);
    cout<<"P86 (1,0) use84=0\norder visited pass"<<endl;
    scan(g);
    if(nodes[5]==0)return 5;
    for(int k=4;k<=15;k++)cout<<k<<" "<<nodes[k]<<" "<<pass[k]<<"\n";
    cout<<"exhausted "<<total<<" maxgap "<<maxgap<<" second-degree moves "<<as2<<endl;
    return 0;
}
