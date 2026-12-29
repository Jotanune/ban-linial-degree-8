// Standalone evaluator of the seven accept expressions in BLCert0..6.
// The only project inputs to a verification run are the certificate bytes.
#include <algorithm>
#include <bit>
#include <climits>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint64_t;
using std::max;
static_assert(CHAR_BIT == 8 && INT_MAX >= 2147483647);
constexpr int height = 24;
constexpr int capacity = 3 + height - 1;
struct Case { int floor, extra, rank, parity, start; };
constexpr Case cases[] = {
    { 9, 0, 0, 0, 0}, { 8, 0, 0, 1, 0}, {18, 2, 0, 0, 0},
    {17, 2, 0, 1, 0}, {39, 0, 1, 0, 1}, {38, 0, 1, 1, 1},
    {18,-1, 1, 1, 1}
};

Word bit(int i) { return Word{1} << i; }
int count(Word b) { return std::popcount(b); }
int divide(int x, int d) { return x / d - int(x % d < 0); } // d > 0
int fix(int x) { return x <= 0 ? 6 : x == 1 ? 3 : x == 2 ? 1 : 0; }

struct Row { int side, degree; Word mask; };
struct Vertex { Word neighbours; int c[2]; };
struct State {
    int n, a[2], f[2];
    Vertex v[capacity];

    explicit State(Case p) : n(3), a{1-p.start, 2-p.parity+p.start},
        f{p.parity, 1+2*p.start}, v{{6,{3,3}}, {5,{3,3}}, {3,{3,3}}} {}

    Word full() const { return bit(n)-1; }
    int size(Word b) const { return count(b & full()); }
    int degree(int i, Word b) const { return count(v[i].neighbours & b); }
    int edges(Word b) const {
        int twice = 0;
        for (Word m = b & full(); m; m &= m-1)
            twice += degree(std::countr_zero(m), b);
        return twice/2;
    }
    int excess(int z, Word b) const {
        int sum = edges(b) - f[z];
        for (Word m = b & full(); m; m &= m-1)
            sum += v[std::countr_zero(m)].c[z] - 3;
        return sum;
    }
    // z = -1 tests the induced degree alone.
    bool minimum4(int z, Word b) const {
        for (Word m = b & full(); m; m &= m-1) {
            int i = std::countr_zero(m);
            if (degree(i,b) + (z < 0 ? 0 : v[i].c[z]) < 4) return false;
        }
        return true;
    }
    bool peels(int z, Word b, int limit) const {
        // Keep any high bits until the first successful deletion.
        while (b) {
            int i = n-1;
            while (i >= 0 && (!(bit(i) & b) || degree(i,b)+v[i].c[z] > limit)) --i;
            if (i < 0) return false;
            b &= full() ^ bit(i);
        }
        return true;
    }
    State grow(Row u) const {
        if (n >= capacity) throw std::logic_error("vertex array capacity");
        State t = *this;
        int z = u.side;
        ++t.a[z];
        t.f[z] += u.degree-3;
        t.v[n].neighbours = u.mask;
        t.v[n].c[z] = u.degree;
        t.v[n].c[1-z] = 8-u.degree-size(u.mask);
        for (int i = 0; i < n; ++i) if (bit(i) & u.mask) {
            t.v[i].neighbours |= bit(n);
            --t.v[i].c[z];
        }
        ++t.n;
        return t;
    }
};

// All numerical bounds at one visit, with signed floor division.
struct Bounds {
    const State &s;
    Case p;
    int e, k;
    Word positive[2]{};
    Bounds(const State &state, Case profile)
        : s(state), p(profile), e(p.parity), k(p.floor) {
        for (int z : {0,1}) {
            int sum = 0, largest = 0;
            for (int i = 0; i < s.n; ++i) {
                int c = s.v[i].c[z];
                sum += c;
                largest = max(largest,c);
                if (c > 0) positive[z] |= bit(i);
            }
            int m = max(largest, divide(8-e+s.f[z],3));
            m = max(m, divide(sum-11-2*s.f[z]-2*p.extra,2));
            k = max(k,s.a[z]+m);
        }
    }
    int small(int n) const { return max(0,2*(n-k)-e) + fix(2*k+e-n); }
    int cap(int t) const {
        int distance = max(-t,t-e);
        int loss = p.extra;
        if (distance <= 2) loss = -e;
        else if (p.extra == 2) {
            if (distance == 3) loss = 1-e;
            if (distance == 4) loss = 1;
            if (distance == 5) loss = 2-e;
        }
        return max(0,2*t-e) + loss + max(fix(k+t),fix(k+e-t));
    }
    bool force(int z, Word b) const {
        int t = s.size(b)-s.a[z], y = s.excess(1-z,s.full()^b);
        return (t < e && s.excess(z,b) >= -e) || (t <= e && y > -e)
            || y > p.extra + fix(k+e-t);
    }
    bool present(int z, Word b) const {
        return s.a[z] < k || s.f[z] >= -4 || s.size(b) > 0;
    }
    int low(int z, Word b, bool strong) const {
        int t = s.size(b)-s.a[z], x = s.excess(z,b);
        int base = 3+x-cap(t-1);
        if (!strong) return base;
        bool a = s.peels(z,b,4);
        Word other = s.full()^b;
        bool usable = (a && p.rank < t) || ((a || p.rank <= e-t+1) &&
            (s.peels(1-z,other,3) || force(1-z,other)));
        return usable ? max(base,4+x+e+p.rank-t) : base;
    }
    int high(Word b) const {
        int t = s.size(b);
        return t < 2 ? 10 : 3*t-3-s.edges(b)+small(t+1);
    }
};

struct Request {
    std::optional<Word> side[2];
    Word need = 0;
};
struct Stats {
    Word integers = 0, visits = 0, projections = 0, swapped = 0, removed = 0;
    Word hints[13]{}, saved = 0, lanes = 0, laneSkips = 0;
    Word intervals = 0, blocked = 0, rows = 0, splits = 0;
    Word lowerCuts = 0, lowerTies = 0, upperCuts = 0, upperTies = 0, strong = 0;
    int depth = 0, maskDepth = 0;
};
struct Rejection { std::size_t offset; std::string_view reason; };

class Checker {
    Case p;
    std::string_view data;
    std::size_t pos = 0;
    std::deque<State> book;
    Stats st;

    void require(bool ok, std::string_view reason) const {
        if (!ok) throw Rejection{pos,reason};
    }
    Word read() {
        Word value = 0;
        for (int i = 0; i < 7; ++i) {
            require(pos < data.size(),"end of stream");
            unsigned char x = static_cast<unsigned char>(data[pos++]);
            require(48 <= x && x <= 111,"invalid digit");
            value |= (Word(x-48) & 31) << (5*i);
            if (x < 80) {
                ++st.integers;
                return value;
            }
        }
        throw Rejection{pos,"integer exceeds seven digits"};
    }
    Request demand(const Bounds &bnd, Word tag) {
        const State &s = bnd.s;
        require(tag < 13 && tag != 9,"unknown hint");
        ++st.hints[tag];
        Request req;
        int z = int(tag & 1);
        if (tag == 4 || tag == 5) {
            require(bnd.present(z,0),"rest");
            req.side[z] = 0;
            return req;
        }
        Word b = read();
        int m = s.size(b), t = m-s.a[z];
        switch (tag) {
        case 0: case 1:
            require(s.excess(z,b) > bnd.cap(t),"cap");
            break;
        case 2:
            require(m >= 3 && s.edges(b) > 3*m-6+bnd.small(m),"small");
            break;
        case 3:
            require(m > 0 && m+3 <= 2*bnd.k+bnd.e &&
                5*m < s.edges(b)+2*bnd.k+bnd.e+6 && s.minimum4(-1,b),"dense");
            break;
        case 6: case 7: {
            Word w = read();
            require((w&b) == w && bnd.present(z,w) && s.minimum4(z,w)
                    && bnd.force(z,b),"one");
            req.side[z] = w;
            break;
        }
        case 8: {
            Word w = s.full()^b;
            require(bnd.present(0,b) && bnd.present(1,w) &&
                    s.minimum4(0,b) && s.minimum4(1,w),"both");
            req.side[0] = b;
            req.side[1] = w;
            break;
        }
        case 10: case 11:
            require(t >= p.rank && t-bnd.e-p.rank < s.excess(z,b)
                    && s.peels(z,b,4),"price");
            break;
        case 12: {
            Word w = read();
            require(m > 0 && (b&w) == b && s.size(w) < 2*bnd.k+bnd.e &&
                    s.minimum4(-1,b),"join core");
            for (int i = 0; i < s.n; ++i)
                require((bit(i)&w) || s.degree(i,w) <= 4,"join complement");
            req.side[0] = req.side[1] = s.full()^w;
            req.need = w;
            break;
        }
        default: throw std::logic_error("unhandled hint");
        }
        return req;
    }

    // Each pending interval carries its own fuel. Push the second half
    // first so the next integer always belongs to the first half.
    void cover(const Bounds &bnd, const Request &req, std::vector<Row> &rows) {
        const State &s = bnd.s;
        struct Interval { Word lo, hi; int fuel; };
        std::vector<Interval> work;
        for (int z : {0,1}) if (req.side[z]) {
            Word w = *req.side[z];
            int first = bnd.low(z,0,p.rank == 1);
            for (int d = 0; d <= 3; ++d) {
                if (d < first) { ++st.laneSkips; continue; }
                ++st.lanes;
                work.push_back({0,bnd.positive[z],s.n+1});
                while (!work.empty()) {
                    auto [lo,hi,fuel] = work.back();
                    work.pop_back();
                    require(fuel > 0,"interval depth");
                    ++st.intervals;
                    st.maskDepth = max(st.maskDepth,s.n+2-fuel);
                    int total = d+s.size(lo), inside = d+s.size(lo&w);
                    if (total > 8 || inside > 3) { ++st.blocked; continue; }
                    if (total == 8) hi = lo;
                    else if (inside == 3) hi = (hi & (s.full()^w)) | lo;
                    if (req.need && s.size(hi & req.need) < 5) {
                        ++st.blocked;
                        continue;
                    }
                    Word op = read();
                    if (!op) {
                        require(lo == hi,"unresolved interval");
                        rows.push_back({z,d,lo & s.full()});
                        ++st.rows;
                        continue;
                    }
                    Word b = (op-1)/4;
                    switch (op % 4) {
                    case 1: {
                        require(b < Word(s.n),"split index");
                        Word x = bit(int(b));
                        work.push_back({lo|x,hi,fuel-1});
                        work.push_back({lo,hi & (s.full()^x),fuel-1});
                        ++st.splits;
                        break;
                    }
                    case 0: case 2: {
                        bool strong = op % 4 == 0;
                        if (strong) ++st.strong;
                        int hit = d+s.size(hi&b);
                        int lower = bnd.low(z,b,strong);
                        require(hit <= lower,"unjustified lower cut");
                        if (hit == lower) {
                            work.push_back({lo|(hi&b),hi,fuel-1});
                            ++st.lowerTies;
                        } else ++st.lowerCuts;
                        break;
                    }
                    case 3: {
                        int hit = s.size(lo&b), upper = bnd.high(b);
                        require(hit >= upper,"unjustified upper cut");
                        if (hit == upper) {
                            work.push_back({lo,(hi & (s.full()^b))|lo,fuel-1});
                            ++st.upperTies;
                        } else ++st.upperCuts;
                        break;
                    }
                    }
                }
            }
        }
    }

    void project(const State &s) {
        Word idx = read();
        require(idx < book.size(),"unknown table entry");
        const State &t = book[std::size_t(idx)];
        Word flip = read();
        Word left = read();
        Word right = read();
        require(flip <= 1 && left+right+Word(t.n) == Word(s.n),"projection sizes");
        // Both states are from the same root. Their parity is fixed by p.
        // The size and partition checks make the concatenation a permutation.
        int order[capacity]{};
        Word seen = 0;
        for (int i = 0; i < s.n; ++i) {
            Word x = read();
            require(x < Word(s.n),"source index");
            order[i] = int(x);
            require(!(seen & bit(order[i])),"repeated source index");
            seen |= bit(order[i]);
        }
        require(seen == s.full(),"incomplete permutation");
        int kept = int(left+right);
        const int *src = order+kept;
        for (int i = 0; i < t.n; ++i)
            for (int j = 0; j < t.n; ++j)
                require(bool(t.v[i].neighbours & bit(j)) ==
                        bool(s.v[src[i]].neighbours & bit(src[j])),"projected adjacency");
        for (int z : {0,1}) {
            int start = z ? int(left) : 0, end = z ? kept : int(left);
            Word gone = 0;
            for (int j = end-1; j >= start; --j) {
                int i = order[j];
                require(s.v[i].c[z] + s.degree(i,gone) <= 3,"projection removal order");
                gone |= bit(i);
            }
            int out = z ^ int(flip);
            require(t.a[out] == s.a[z]-count(gone) &&
                    t.f[out] == -s.excess(z,gone),"projected side totals");
            for (int i = 0; i < t.n; ++i)
                require(t.v[i].c[out] == s.v[src[i]].c[z]+s.degree(src[i],gone),
                        "projected contacts");
        }
        ++st.projections;
        st.swapped += flip;
        st.removed += left+right;
    }

    void visit(const State &s) {
        ++st.visits;
        st.depth = max(st.depth,s.n-2);
        Word op = read();
        if (op == 18) { project(s); return; }
        Bounds bnd(s,p);
        Request req = demand(bnd,op/2);
        std::vector<Row> rows;
        cover(bnd,req,rows);
        // At level 24 a visit may close or reuse but no child may be visited.
        require(s.n < capacity || rows.empty(),"visit depth");
        for (Row r : rows) visit(s.grow(r));
        if (op & 1) {
            book.push_back(s);
            ++st.saved;
        }
    }
public:
    Checker(Case c, std::string_view bytes) : p(c), data(bytes) {}
    Stats run() {
        visit(State(p));
        require(pos == data.size(),"trailing bytes");
        Word nodes = st.projections;
        for (Word n : st.hints) nodes += n;
        if (nodes != st.visits || st.rows+1 != st.visits || st.saved != book.size() ||
            st.intervals != st.lanes+2*st.splits+st.lowerTies+st.upperTies ||
            st.intervals != st.blocked+st.rows+st.splits+st.lowerCuts+st.lowerTies+
                            st.upperCuts+st.upperTies)
            throw std::logic_error("accounting mismatch");
        return st;
    }
};

std::string path(int i) { return "Certificates/p"+std::to_string(i)+".bl"; }
std::string load(const std::string &name) {
    std::ifstream in(name,std::ios::binary | std::ios::ate);
    std::streamoff n = in.tellg();
    if (n < 0 || n > 256*1024*1024) throw std::runtime_error("file size or open error: "+name);
    std::string data(std::size_t(n),'\0');
    in.seekg(0);
    if (!in.read(data.data(),n) || in.peek() != std::char_traits<char>::eof() || in.bad())
        throw std::runtime_error("read error: "+name);
    return data;
}

void controls() {
    std::string sample = load(path(3));
    if (sample.size() < 3646) throw std::runtime_error("missing p3 sample");
    auto reject = [](std::string_view name, int i, std::string_view bytes,
                     std::string_view reason) {
        try { Checker(cases[i],bytes).run(); }
        catch (Rejection r) {
            if (r.reason != reason) throw;
            std::cout << "REJECT " << name << " consumed=" << r.offset << " " << r.reason << '\n';
            return;
        }
        throw std::runtime_error("unexpected acceptance: "+std::string(name));
    };
    reject("empty",3,"","end of stream");
    reject("partial-integer",3,"P","end of stream");
    reject("out-of-alphabet",3,"p","invalid digit");
    reject("overlong",3,"PPPPPPP0","integer exceeds seven digits");
    reject("unused-opcode",3,"C","unknown hint");
    reject("premature-reference",3,"B0","unknown table entry");
    reject("false-cap",3,"00","cap");
    reject("false-price",3,"D0","price");
    reject("false-join",3,"H77","join core");
    reject("invalid-split",3,"8=","split index");
    reject("early-leaf",3,"80","unresolved interval");
    reject("false-upper-cut",3,"83","unjustified upper cut");
    reject("exhausted-interval",3,"81111","interval depth");
    reject("p3-under-p4",4,sample,"unjustified lower cut");
    // Zero-based offsets in the pinned p3 stream. These changes exercise
    // projection tests after a valid prefix, without altering the source.
    auto prefix = sample.substr(0,571);
    prefix[560] = '1';
    reject("p3-wrong-flip",3,prefix,"projected side totals");
    prefix[560] = sample[560];
    prefix[564] = prefix[563];
    reject("p3-duplicate",3,prefix,"repeated source index");
    prefix[564] = sample[564];
    std::swap(prefix[564],prefix[565]);
    reject("p3-broken-edges",3,prefix,"projected adjacency");
    prefix = sample.substr(0,3646);
    std::swap(prefix[3643],prefix[3644]);
    reject("p3-broken-contacts",3,prefix,"projected contacts");
    reject("p3-truncated",3,std::string_view(sample).substr(0,sample.size()-1),"end of stream");
    sample += '0';
    reject("p3-extended",3,sample,"trailing bytes");
}

void check(int i, const std::string &name) {
    const Case p = cases[i];
    std::string data = load(name);
    std::cout << "p" << i << " limits=(" << p.floor << ',' << p.extra << ',' << p.rank
              << ") root=(" << p.parity << ',' << p.start << ") file=" << name << std::endl;
    Stats t = Checker(p,data).run();
    std::cout << "ACCEPT bytes=" << data.size() << " integers=" << t.integers
              << " visits=" << t.visits << " depth=" << t.depth << " saved=" << t.saved
              << " references=" << t.projections << " flipped=" << t.swapped
              << " removed=" << t.removed << "\nhints[0..12]=";
    for (Word n : t.hints) std::cout << ' ' << n;
    std::cout << "\nlanes=" << t.lanes << " skipped=" << t.laneSkips
              << " intervals=" << t.intervals << " maskDepth=" << t.maskDepth
              << " blocked=" << t.blocked << " rows=" << t.rows << " splits=" << t.splits
              << " lowerCuts=" << t.lowerCuts << " lowerTies=" << t.lowerTies
              << " strong=" << t.strong << " upperCuts=" << t.upperCuts
              << " upperTies=" << t.upperTies << std::endl;
}
} // namespace

int main(int argc, char **argv) {
    try {
        std::string_view arg = argc > 1 ? argv[1] : "";
        if (argc == 2 && arg == "--controls") controls();
        else if (argc == 2 && arg == "--all") {
            for (int i = 0; i < 7; ++i) check(i,path(i));
        } else if ((argc == 2 || argc == 3) && arg.size() == 1 && arg[0] >= '0' && arg[0] <= '6') {
            int i = arg[0]-'0';
            check(i,argc == 3 ? std::string(argv[2]) : path(i));
        } else throw std::runtime_error("usage: checker --controls | --all | PROFILE [FILE]");
    } catch (Rejection r) {
        std::cerr << "REJECT consumed=" << r.offset << " " << r.reason << '\n';
        return 1;
    } catch (const std::exception &e) {
        std::cerr << "ERROR " << e.what() << '\n';
        return 2;
    }
}
