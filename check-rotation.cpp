// Local finite checks for Sections 3 and 4 of quarter-turns.tex.
// g++ -std=c++17 -O2 check-rotation.cpp -o /tmp/check-rotation && /tmp/check-rotation
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

int mod(int x, int n) { return (x % n + n) % n; }
int root(int p) {
    for (int i=1; i<p; ++i) if ((i*i+1)%p == 0) return i;
    throw "no square root";
}
struct Offset { int x,y,s,t; };

// Row/column construction, followed by direct checks of both signs.
vector<Offset> offsets(int a, int b) {
    auto line = [](int p, int sign) {
        vector<int> chi(p,-1);
        chi[0]=0;
        for (int x=1; x<p; ++x) chi[x*x%p]=1;
        vector<vector<int>> shifts(p);
        for (int x=0; x<p; ++x) {
            int c=1;
            if (sign && x)
                while (c<p && (chi[c]!=sign*chi[x] || chi[(2*c-1)%p]!=1)) ++c;
            assert(c<p);
            int e=c*x%p;
            shifts[e].push_back(mod(x-e,p));
        }
        for (int x=0; x<p; ++x)
            assert(int(shifts[x].size())==1+sign*chi[x]);
        return shifts;
    };
    auto character = [](int p) {
        vector<int> ch(p,-1);
        ch[0]=0;
        for (int i=1; i<p; ++i) ch[i*i%p]=1;
        return ch;
    };
    auto ca=character(a), cb=character(b);
    vector<Offset> result;
    for (int i=-1; i<=1; ++i) for (int j=-1; j<=1; ++j) {
        auto sa=line(a,j), sb=line(b,i);
        for (int x=0; x<a; ++x) if (ca[x]==i)
            for (int y=0; y<b; ++y) if (cb[y]==j)
                for (int k=0; k<1+i*j; ++k)
                    result.push_back({x,y,sa[x][k],sb[y][k]});
    }
    assert(int(result.size())==a*b);
    for (int sign:{-1,1}) {
        vector<int> first(a*b), second(a*b);
        for (auto [x,y,s,t]:result) {
            assert(++first[mod(x+sign*s,a)*b+y]==1);
            assert(++second[x*b+mod(y+sign*t,b)]==1);
        }
    }
    return result;
}

constexpr int L=443, n=L*L;
constexpr int small[2]={13,17}, large[2]={449,457}, digit[2]={5849,7789};
// A fixed division into disjoint active sets and a doubly inactive region.
constexpr int m1=170, m2=52;
static_assert(m1%13==1 && m1%17==0 && m2%13==0 && m2%17==1 && L-m1-m2==13*17);
struct Record { int label[2]; int Z; };
Record record(int v, int s0, int s1) {
    if (v<m1) return {{-1,v%17},v-v%17+mod(v+s1,17)};
    if (v<m1+m2) {
        int h=(v-m1)%13;
        return {{h,-1},v-h+mod(h+s0,13)};
    }
    int t=v-m1-m2, i=t%13, j=t/13;
    return {{i,j},m1+m2+mod(i+s0,13)+13*mod(j+s1,17)};
}

pair<int,int> rotate(int x,int y,int turns) {
    while (turns--) { int tmp=x; x=-y; y=tmp; }
    return {x,y};
}

// Hold the monitored beta fixed. Within each block the clock shift
// gives a permutation. Tabulate its inverse by enumerating the entries.
vector<int> preimages(int p, int target) {
    vector<int> result(p,-1);
    for (int shift=0; shift<p; ++shift)
        for (int h=0; h<p; ++h)
            if ((h+shift)%p==target) result[shift]=h;
    return result;
}
void check(int seed) {
    int a=small[seed], b=large[seed], r=digit[seed];
    int blocks=0;
    while ((r-blocks*b)%a) ++blocks;
    assert(blocks>0 && blocks<a && r-blocks*b>=a);
    auto table=offsets(a,b);
    for (int turn=0; turn<4; ++turn) for (bool useB:{false,true}) {
        // Hold target U and high W fixed at boundaries. Check the entire
        // (low W,c) fiber. The companion contributes a known constant.
        int U=useB ? n-1 : 0, highW=useB ? 0 : L-1;
        int targetA=useB ? a-1 : 0, targetB=useB ? 1 : b-1;
        auto preA=preimages(a,a-2), preB=preimages(b,b-3);
        vector<unsigned char> seen(L*a*b);
        int count=0;
        int sa=1, sb=1;
        for (int i=0;i<turn;++i) { sa=sa*root(a)%a; sb=sb*root(b)%b; }
        int ca=turn%2 ? -sa:sa, cb=turn%2 ? -sb:sb;
        // Enumerate the actual rotated position offsets. A source
        // must have first coordinate divisible by L.
        for (int tau=0;tau<L;++tau) for (int j=0;j<L;++j) {
            auto [du,dw]=rotate(L*tau+j,mod(-tau,L),turn);
            if (mod(U-du,L)) continue;
            int v=mod(U-du,n)/L;
            for (auto [x,y,s,t]:table) {
                int sA=mod(targetA-sa*s,a), sB=mod(targetB-sb*t,b);
                Record rec=seed ? record(v,11,sA) : record(v,sA,15);
                int h=rec.label[seed];
                int cx=0,cy=0;
                if (turn%2) {
                    // The fixed first digit is in an a-block of label 3.
                    cx=h<0 ? 3 : h;
                } else {
                    // The fixed second digit is in a b-block of label 5.
                    cy=5;
                }
                if (turn%2 || h<0) {
                    if (useB) cy+=preB[sB];
                    else cx+=preA[sA];
                } else cx+=h;
                cx=mod(cx+ca*x,a);
                cy=mod(cy+cb*y,b);
                int low=mod(rec.Z-v,L);
                int dummy=mod(highW-mod(low+dw,n)/L,L);
                int W=mod(dummy*L+low+dw,n);
                assert(W/L==highW);
                int id=(W%L*a+cx)*b+cy;
                assert(seen[id]==0);
                seen[id]=1;
                ++count;
            }
        }
        assert(count==int(seen.size()));
        cout<<"seed "<<seed+1<<", "<<90*turn<<" degrees, "
            <<(useB?"b":"a")<<" block: "<<count<<" distinct targets\n";
    }
}
int main() {
    check(0);
    check(1);
}
