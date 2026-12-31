// Exact finite prime-pair and sparse ladder certificate.
// Compile g++ -O3 -std=c++17 r7_sparse_ladder.cpp -o r7; ./r7 20000000000 ladder.tsv
#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t; using u128=__uint128_t;
constexpr int X=1000000, P=998244353, ROOT=3, NN=1<<18, AMIN=(X+4)/6, BMIN=(X+2)/4;
constexpr int RLO=480000,RHI=560000;
constexpr u64 GMAX=225600, LIMIT=20000000000ULL;
int mpow(int a,int k){int r=1;while(k){if(k&1)r=(u64)r*a%P;a=(u64)a*a%P;k>>=1;}return r;}
void ntt(vector<int>&a,bool inv){
 int n=a.size();
 for(int i=1,j=0;i<n;i++){int bit=n>>1;while(j&bit){j^=bit;bit>>=1;}j^=bit;if(i<j)swap(a[i],a[j]);}
 for(int l=2;l<=n;l*=2){int z=mpow(ROOT,(P-1)/l);if(inv)z=mpow(z,P-2);vector<int> w(l/2,1);for(int j=1;j<l/2;j++)w[j]=(u64)w[j-1]*z%P;
 for(int i=0;i<n;i+=l)for(int j=0;j<l/2;j++){int u=a[i+j],v=(u64)a[i+j+l/2]*w[j]%P;int x=u+v,y=u-v;a[i+j]=x>=P?x-P:x;a[i+j+l/2]=y<0?y+P:y;}}
 if(inv){int z=mpow(n,P-2);for(int&v:a)v=(u64)v*z%P;}
}
u64 powmod(u64 a,u64 e,u64 p){u64 v=1;while(e){if(e&1)v=(u128)v*a%p;a=(u128)a*a%p;e>>=1;}return v;}
bool prime(u64 n){
 if(n<2)return false;
 for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})if(n%p==0)return n==p;
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 // Jaeschke 1993: first 7 prime bases deterministic below 341550071728321.
 assert(n<341550071728321ULL);
 for(u64 a:{2,3,5,7,11,13,17}){u64 v=powmod(a,d,n);if(v==1||v==n-1)continue;bool ok=false;for(int j=1;j<s;j++){v=(u128)v*v%n;if(v==n-1){ok=true;break;}}if(!ok)return false;}return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;u64 T=stoull(argv[1]);if(T<2000000||T>LIMIT)return 2;
 vector<bool> isp(1500001,true);isp[0]=isp[1]=false;
 for(int i=2;i*i<=1500000;i++)if(isp[i])for(int j=i*i;j<=1500000;j+=i)isp[j]=false;
 vector<int>A(NN),B(NN);int ca=0,cb=0,ma=0,mb=0;
 static_assert(NN> (1500000-1)/6-AMIN+(1500000-1)/4-BMIN);
 for(int a=AMIN;6*a+1<=1500000;a++)if(isp[6*a+1]){assert(6*a+1>=X);A[a-AMIN]=1;ca++;ma=a-AMIN;}
 for(int b=BMIN;4*b+1<=1500000;b++)if(isp[4*b+1]){assert(4*b+1>=X);B[b-BMIN]=1;cb++;mb=b-BMIN;}
 assert(ma+mb<NN&&min(ca,cb)<P);
 ntt(A,0);ntt(B,0);for(int i=0;i<NN;i++)A[i]=(u64)A[i]*B[i]%P;ntt(A,1);
 int mn=INT_MAX,at=0,mx=0;
 for(int R=RLO;R<=RHI;R++){int v=A[R-AMIN-BMIN];if(R%5==0){int p=12*(R/5)+1;if(p>=X&&p<=1500000&&isp[p])v--;}if(v<mn){mn=v;at=R;}mx=max(mx,v);}
 cout<<"pair_counts "<<ca<<" "<<cb<<" min "<<mn<<" at "<<at<<" max "<<mx<<endl;
 if(mn<3)return 3;
 ofstream f(argv[2]);if(!f)return 4;
 u64 lo=0,hi=ULLONG_MAX,nt=0;
 assert(T<(u64)X*X);
 for(int c=0;c<8;c++){
  u64 residue=6*c+1, first=1500001+(residue+48-1500001%48)%48;
  while(first<=T&&!prime(first))first+=48;
  if(first>T)return 5;
  u64 t=first,gap=0,nodes=1;f<<c<<"\t"<<t<<"\n";
  // Sparse greedy: no need to enumerate intervening primes.
  while(t<T-GMAX){
    u64 next=t+GMAX;
    while(next>t&&!prime(next))next-=48;
    if(next<=t){cerr<<"GAP_FAIL "<<c<<" "<<t<<endl;return 6;}
    gap=max(gap,next-t);t=next;nodes++;f<<c<<"\t"<<t<<"\n";
  }
  if(t>T||t<T-GMAX||t%48!=residue||gap>GMAX)return 7;
  u64 L=1039+16ULL*RLO+17*(first-1)/3,H=1039+16ULL*RHI+17*(t-1)/3;
  // L,H odd and each congruent to the same class modulo 16.
  assert((L-H)%16==0&&((L&1)==1));
  assert((17*GMAX/3)<=16ULL*(RHI-RLO+1));
  lo=max(lo,L-15);hi=min(hi,H+15-9);nt+=nodes;
  cout<<"class "<<c<<" first "<<first<<" last "<<t<<" gap "<<gap<<" nodes "<<nodes<<" L "<<L<<" H "<<H<<endl;
 }
 f.close();if(!f)return 8;cout<<"coverage "<<lo<<" "<<hi<<" nodes "<<nt<<endl;
 if(lo>hi)return 9;
}
