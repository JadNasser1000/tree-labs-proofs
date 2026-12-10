// Exact synthesis on C4 x C4. Gaussian integer arithmetic, no tolerances.
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

struct Gauss {
    int re = 0, im = 0;
    bool operator==(const Gauss& b) const { return re == b.re && im == b.im; }
};
Gauss operator+(Gauss a, Gauss b) { return {a.re+b.re, a.im+b.im}; }
Gauss operator*(Gauss a, Gauss b) { return {a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re}; }
Gauss conj(Gauss a) { return {a.re,-a.im}; }
Gauss unit(int k) {
    constexpr Gauss roots[] = {{1,0},{0,1},{-1,0},{0,-1}};
    return roots[(k%4+4)%4];
}
void require(bool b) { if (!b) throw std::runtime_error("exact identity failed"); }
constexpr int n=16;
using Symbol=std::array<Gauss,n*n>;
int add(int x, int y) { return (x%4+y%4)%4+4*((x/4+y/4)%4); }
int neg(int x) { return (4-x%4)%4+4*((4-x/4)%4); }
int phase(int k, int x) { return (k%4*(x%4)+k/4*(x/4))%4; }
int inverse(int z) { return n*neg(z/n)+neg(z%n); }
struct Window {
    std::vector<int> points;
    std::set<std::vector<int>> characters;
};

int main() {
    std::vector<Window> cover;
    std::set<std::set<int>> cyclic;
    std::array<int,n*n> first;
    first.fill(-1);
    for (int g=0; g<n; ++g) {
        std::set<int> h;
        for (int v=0; h.insert(v).second; v=add(v,g)) {}
        if (!cyclic.insert(h).second) continue;
        Window window;
        for (int t : h) for (int k=0; k<n; ++k) {
            if (phase(k,g)!=0) continue;
            int z=n*t+k;
            if (first[z]<0) first[z]=static_cast<int>(cover.size());
            window.points.push_back(z);
        }
        for (int a=0; a<n; ++a) for (int b=0; b<n; ++b) {
            std::vector<int> values;
            for (int z: window.points)
                values.push_back((4+phase(z%n,a)-phase(b,z/n))%4);
            window.characters.insert(values);
        }
        require(window.points.size()==n && window.characters.size()==n);
        cover.push_back(window);
    }

    std::vector<Symbol> real_basis;
    for (int z=0; z<n*n; ++z) {
        require((first[z]>=0)==(phase(z%n,z/n)==0));
        int w=inverse(z);
        require(first[z]==first[w]);
        if (first[z]<0 || z>w) continue;
        Symbol even{};
        even[z]=even[w]={1,0};
        real_basis.push_back(even);
        if (z!=w) {
            Symbol odd{};
            odd[z]={0,1}; odd[w]={0,-1};
            real_basis.push_back(odd);
        }
    }
    int coeffs=0;
    for (const Symbol& f: real_basis) {
        Symbol reconstructed{};
        for (size_t j=0; j<cover.size(); ++j) {
            const auto& window=cover[j];
            for (const auto& exponents: window.characters) {
                Gauss coeff;
                for (size_t i=0; i<window.points.size(); ++i) {
                    int z=window.points[i];
                    if (first[z]==static_cast<int>(j))
                        coeff=coeff+conj(unit(exponents[i]))*f[z];
                }
                require(coeff.im==0);
                ++coeffs;
                for (size_t i=0; i<window.points.size(); ++i) {
                    int z=window.points[i];
                    reconstructed[z]=reconstructed[z]+coeff*unit(exponents[i]);
                }
            }
        }
        for (int z=0; z<n*n; ++z) require(reconstructed[z]==Gauss{n,0}*f[z]);
    }

    // Verify X_(E_rs)^*(z)=k(t) conjugate(X_Ers(z^-1)) also off S.
    int adjoints=0;
    for (int r=0; r<n; ++r) for (int s=0; s<n; ++s)
        for (int t=0; t<n; ++t) for (int k=0; k<n; ++k) {
            Gauss lhs = add(s,t)==r ? unit(phase(k,r)) : Gauss{};
            Gauss inv = add(r,neg(t))==s ? unit(phase(neg(k),s)) : Gauss{};
            require(lhs==unit(phase(k,t))*conj(inv));
            ++adjoints;
        }
    std::cout << "C4xC4: cyclic rectangles=" << cover.size() << ", real basis="
              << real_basis.size() << ", real Fourier coefficients=" << coeffs
              << ", matrix-unit adjoint checks=" << adjoints << "\n";
    std::cout << "PASS exact global first-piece synthesis and twisted adjoint\n";
}

