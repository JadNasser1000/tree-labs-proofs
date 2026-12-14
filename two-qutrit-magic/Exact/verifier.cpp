#include<bits/stdc++.h>
#include<gmpxx.h>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using ll=long long;
using big=__int128;
string s(big a) {
 if (a<0) return "-"+s(-a);
 if (a<10) return string(1,'0'+a);
 return s(a/10)+char('0'+a%10);
}
int p[9],chi[100000],X[9],Y[9];
using perm=array<int,9>;
vector<perm> fg,ag;
constexpr ll radix=2357947691LL;
map<int,ll> M[11];
int hv(int a,int b, int mul=1) {
 int z=0;
 for(int k:{1,3,9,27,81}) z+=k*((a/k+mul*(b/k)+729)%3);
 return z;
}
unordered_map<int,int> ch;
int act(int a,perm m) {
 int out=0;
 for(int j=0;j<9;++j) {
  out+=(a%11)*p[m[j]];
  a/=11;
 }
 return out;
}
unordered_map<ll,short> O;
vector<pair<int,int>> pairs;
vector<ll> wt, H,I;

void setup() {
 for(int j=0;j<9;++j) {
  p[j]=j?11*p[j-1]:1;
  int x=X[j]=j/3,y=Y[j]=j%3;
  chi[j]=x+3*y+9*(x*x%3)+27*(y*y%3)+81*(x*y%3);
 }
 ch[0]=0;
 M[0][0]=1;
 for(int n=1;n<=10;++n) for (auto [m,d]:M[n-1]) for(int j=0;j<9;++j){
  M[n][m+p[j]]+=d;
  ch[m+p[j]]=hv(ch[m],chi[j]);
 }
 for(int a=0;a<9;++a)for(int b=0;b<9;++b)for(int c=0;c<9;++c){
  perm g;
  for(int j=0;j<9;++j)
   g[j]=3*((X[c]+X[a]*X[j]+X[b]*Y[j])%3)+(Y[c]+Y[a]*X[j]+Y[b]*Y[j])%3;
  if(set<int>(g.begin(),g.end()).size()==9)ag.push_back(g);
  if(c==0 && ((a==3 && Y[b]==1)||(a==1&&b==3)))fg.push_back(g);
 }
 assert(ag.size()==432&&fg.size()==4);
 vector<vector<int>> groups(243);
 for(auto [m,d]:M[10]) groups[ch[m]].push_back(m);
 O.reserve(8400000);
 for(auto [m,d]:M[10]) for(auto n:groups[ch[m]]) {
  if(O.count(m*radix+n))continue;
  auto k=pairs.size();
  pairs.push_back({m,n});
  auto before=O.size();
  for(auto g:ag){
   int a=act(m,g),b=act(n,g);
   O[a*radix+b]=O[b*radix+a]=k;
  }
  assert(O.size()>before); wt.push_back(ll(O.size()-before)*d*M[10].at(n));
 }
 assert(pairs.size()==10328);
 H.resize(10328); I.resize(10328);
 cerr<<"orbits "<<pairs.size()<<" "<<O.size()<<endl;
 for(auto [m,d]:M[10])I[O.at(m*radix+m)]+=d;
 // Compute output for each ordered input directly via two Weyls and two adjoints.
 map<pair<int,int>,ll> h;
 for(int i=0;i<9;++i)for(int j=0;j<9;++j)for(int k=0;k<9;++k)for(int l=0;l<9;++l) {
  int a=(X[i]+X[j]-X[k]-X[l]+6)%3,b=(Y[i]+Y[j]-Y[k]-Y[l]+6)%3;
  auto shift=[&](int n,int z){ return p[3*((X[n]+3+a*z)%3)+(Y[n]+3+b*z)%3]; };
  h[{p[i]+p[j]+p[k]+p[l],shift(i,1)+shift(j,1)+shift(k,-1)+shift(l,-1)}]++;
 }
 for(auto [mn,d]:h)for(auto [t,w]:M[6])H[O.at((mn.first+t)*radix+mn.second+t)]+=w*d;
 cerr<<"objective "<<h.size()<<endl;
}
constexpr int L=10328, N=8487, T=378;
constexpr long D=8*59049;
using Z=mpz_class;
using Vec=vector<Z>;
vector<vector<big>> squares(){
 vector<pair<int,int>> idx;
 for(auto [m,d]:M[5])for(auto [e,w]:M[5])
   if(ch.at(m)==ch.at(e))idx.emplace_back(m,e);
 assert(idx.size()==N);
 vector<short> ord;
 ord.reserve(size_t(N)*(N+1)/2);
 for(int x=0;x<N;x++){
  auto [i,j]=idx[x];
  for(int y=0;y<=x;y++){
   auto [k,l]=idx[y];
   ord.push_back(O.at((i+l)*radix+j+k));
  }
 }
 vector<vector<big>> C(T,vector<big>(L,0));
 for(int k=0;k<T;k++){
  vector<ll> z(N);
  big l1=0;
  for(auto &v:z){
   cin>>v;assert(cin);l1+=v<0?-big(v):big(v);
  }
  assert(l1>0 && l1<(big(1)<<63));
  size_t at=0;
  for(int i=0;i<N;i++){
   if(z[i]==0){at+=i+1;continue;}
   for(int j=0;j<i;j++)C[k][ord[at++]]+=big(2)*z[i]*z[j];
   C[k][ord[at++]]+=big(z[i])*z[i];
  }
  assert(at==ord.size());
 }
 string junk;assert(!(cin>>junk));
 cerr<<"Checked "<<T<<" exact squares on "<<N<<" monomials"<<endl;
 return C;
}
Vec combine(const vector<vector<big>>& C,const char *file){
 ifstream in(file);in>>hex;
 Z q;in>>q;assert(in&&q>0);
 Vec r(L);
 for(int i=0;i<L;i++)r[i]=q*long(81*H[i]-17*I[i]);
 for(int k=0;k<T;k++){
  Z t;in>>t;assert(in&&t>0);
  for(int j=0;j<L;j++){
   auto val=C[k][j];
   if(!val)continue;
   Z z(s(val));
   mpz_submul(r[j].get_mpz_t(),z.get_mpz_t(),t.get_mpz_t());
  }
 }
 string junk;assert(!(in>>junk));
 cerr<<"Positive weights. Common denominator bits "<<mpz_sizeinbase(q.get_mpz_t(),2)<<endl;
 return r;
}
using coeff=array<int,3>;
struct Term {int id;coeff a;};
using Table=map<int,vector<Term>>;
map<int,Table> cache;
unordered_map<int,int> number;
vector<int> rankInChar;
vector<vector<short>> look;
void initLook(){
 vector<int> sizes(243);
 for(auto [m,d]:M[10]){
  number[m]=rankInChar.size();
  rankInChar.push_back(sizes[ch.at(m)]++);
 }
 for(auto [m,d]:M[10])look.emplace_back(sizes[ch.at(m)],-1);
 for(auto [key,orbit]:O){
  int i=number.at(int(key/radix)), j=number.at(int(key%radix));
  look[i][rankInChar[j]]=orbit;
 }
 for(auto &v:look)for(auto x:v)assert(x>=0&&x<L);
 O.clear();
}
Table& expansion(int m){
 if(cache.count(m))return cache.at(m);
 unordered_map<int,coeff> a;
 a[0]={1,0,0};
 for(int j=0;j<9;j++)for(int k=0;k<(m/p[j])%11;k++){
  unordered_map<int,coeff> b;
  for(auto [z,c]:a)for(int y=0;y<3;y++){
   auto& v=b[z+p[3*X[j]+y]];
   for(int u=0;u<3;u++)v[(u+y*Y[j])%3]+=c[u];
  }
  a.swap(b);
 }
 auto& table=cache[m];
 for(auto [z,c]:a)if(c[0]!=c[1]||c[1]!=c[2])
    table[ch.at(z)].push_back({number.at(z),c});
 return table;
}
using Rows=vector<vector<pair<int,ll>>>;
Rows fourier(){
 initLook();
 Rows matrix(L);
 for(int z=0;z<L;z++){
  auto [m,n]=pairs[z];
  vector<ll> row(L);
  for(auto g:fg){
   auto& left=expansion(act(m,g));
   auto& right=expansion(act(n,g));
   for(auto &[u,terms]:left){
    if(!right.count(u))continue;
    auto& terms2=right.at(u);
    for(auto& [i,c]:terms){
     auto& ix=look[i];
     ll sum=c[0]+c[1]+c[2];
     ll a=3*c[0]-sum,b=3*c[1]-sum,h=3*c[2]-sum;
     for(auto &[j,d]:terms2)
      row[ix[rankInChar[j]]]+=a*d[0]+b*d[1]+h*d[2];
    }
   }
  }
  for(int j=0;j<L;j++)if(row[j])matrix[z].emplace_back(j,row[j]);
  if(z%2000==0)cerr<<"Fourier row "<<z<<endl;
 }
 return matrix;
}
Vec transposeMultiply(const Rows& A,const Vec& x){
 Vec y(L);
 for(int i=0;i<L;i++)for(auto [j,a]:A[i]){
  if(a>0)mpz_addmul_ui(y[j].get_mpz_t(),x[i].get_mpz_t(),a);
  else mpz_submul_ui(y[j].get_mpz_t(),x[i].get_mpz_t(),-a);
 }
 return y;
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 assert(argc==2 && sizeof(long)==8);
 setup();
 assert(M[10].size()==43758&&O.size()==7988904);
 assert(accumulate(H.begin(),H.end(),0LL)==3486784401LL);
 assert(accumulate(I.begin(),I.end(),0LL)==3486784401LL);
 auto C=squares();
 auto A=fourier();
 auto v=combine(C,argv[1]);
 auto w=transposeMultiply(A,v);
 cerr<<"First transpose multiplication complete"<<endl;
 auto y=transposeMultiply(A,w);
 for(int i=0;i<L;i++)assert(18*y[i]+(3*D)*w[i]-(D*D)*v[i]==0);
 cout<<"PASS. All 10328 projected residuals vanish exactly."<<endl;
}
