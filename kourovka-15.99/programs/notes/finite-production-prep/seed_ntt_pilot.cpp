#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <fstream>
using namespace std;
using u32=uint32_t; using u64=uint64_t; using i64=int64_t;
constexpr u32 P=469762049, G=3;
static u32 power(u32 x,u64 n){u32 a=1;for(;n;n>>=1,x=u64(x)*x%P)if(n&1)a=u64(a)*x%P;return a;}
static void ntt(vector<u32>& a,bool inv){
 size_t n=a.size();assert(n>0&&(n&(n-1))==0&&(P-1)%n==0);
 for(size_t i=1,j=0;i<n;i++){size_t bit=n>>1;while(j&bit){j^=bit;bit>>=1;}j^=bit;if(i<j)swap(a[i],a[j]);}
 for(size_t h=1;h<n;h<<=1){
  u32 w0=power(G,(P-1)/(2*h));if(inv)w0=power(w0,P-2);
  for(size_t i=0;i<n;i+=2*h){
   u32 w=1;
   for(size_t j=0;j<h;j++){
    u32 u=a[i+j],v=u64(a[i+j+h])*w%P;
    a[i+j]=(u+v>=P?u+v-P:u+v); a[i+j+h]=(u>=v?u-v:u+P-v);w=u64(w)*w0%P;
   }
  }
 }
 if(inv){u32 ni=power(n,P-2);for(auto& x:a)x=u64(x)*ni%P;}
}
static i64 ceildiv(i64 a,i64 b){return (a+b-1)/b;}
int main(int argc,char**argv){
 i64 X=argc>1?stoll(argv[1]):100000;assert(1000<=X&&X<=300000000);
 auto start=chrono::steady_clock::now();
 auto secs=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 for(u32 d=2;u64(d)*d<=P;d++)assert(P%d);
 assert(power(G,(P-1)/2)==P-1&&power(G,(P-1)/7)!=1);
 const i64 p2lo=X,p2hi=169*X/100,p3lo=ceildiv(170*X,100),p3hi=199*X/100;
 vector<bool> prime(p3hi+1,true);prime[0]=prime[1]=false;
 for(i64 d=2;d*d<=p3hi;d++)if(prime[d])for(i64 k=d*d;k<=p3hi;k+=d)prime[k]=false;
 auto t_sieve=secs();
 i64 l2=ceildiv(p2lo-1,6),h2=(p2hi-1)/6,l3=ceildiv(p3lo-1,12),h3=(p3hi-1)/12;
 i64 U=ceildiv(49*X,100),V=71*X/100;
 i64 span2=h2-l2+1,span3=(h3-l3)/2+1;
 size_t len=1;while(len<size_t(span2+span3-1))len<<=1;
 assert(len<=1u<<26&&span2<P);
 vector<u32>A(len),B(len),out(V-U+1);
 size_t ct2=0, ct3=0;
 for(i64 a=l2;a<=h2;a++) if(prime[6*a+1])A[a-l2]=1,ct2++;
 ntt(A,false);
 for(int e=0;e<2;e++){
  fill(B.begin(),B.end(),0);
  i64 start3=l3+((l3^e)&1),end3=h3-((h3^e)&1),off=(start3-e)/2;
  for(i64 a=start3;a<=end3;a+=2)if(prime[12*a+1])B[(a-e)/2-off]=1,ct3++;
  ntt(B,false);for(size_t j=0;j<len;j++)B[j]=u64(B[j])*A[j]%P;ntt(B,true);
  i64 first=U+((U^e)&1);
  for(i64 R=first;R<=V;R+=2){
   i64 j=(R-e)/2-l2-off;assert(j>=0&&j<i64(len));
   out[R-U]=B[j];assert(out[R-U]<=ct2);
  }
 }
 double t_conv=secs()-t_sieve;
 size_t check=0;
 auto direct=[&](i64 R){u32 count=0;for(i64 a=l2;a<=h2;a++)if(prime[6*a+1]){i64 b=R-2*a;if(l3<=b&&b<=h3&&prime[12*b+1])count++;}return count;};
 if(X<=100000){
  vector<u32> brute(out.size());vector<i64> p2,p3;
  for(i64 a=l2;a<=h2;a++)if(prime[6*a+1])p2.push_back(a);
  for(i64 b=l3;b<=h3;b++)if(prime[12*b+1])p3.push_back(b);
  for(auto a:p2)for(auto b:p3){i64 R=2*a+b;if(U<=R&&R<=V)brute[R-U]++;}
  assert(out==brute);check=out.size();
 }else{
  // evenly spaced plus actual minimum; this checks the indexing but is not independent full-scale certification
  for(int j=0;j<=32;j++){i64 R=U+(V-U)*j/32;assert(out[R-U]==direct(R));check++;}
 }
 auto it=min_element(out.begin(),out.end());i64 arg=U+(it-out.begin());assert(*it==direct(arg));check++;
 if(argc>2){ // explicit little-endian uint32 counts, one per R=U..V, for independent compare
  ofstream f(argv[2],ios::binary);for(u32 x:out){unsigned char b[4]={(unsigned char)x,(unsigned char)(x>>8),(unsigned char)(x>>16),(unsigned char)(x>>24)};f.write((char*)b,4);}assert(f.good());
 }
 cout<<"PASS X="<<X<<" p2="<<ct2<<" p3="<<ct3<<" NTT="<<len<<" U="<<U<<" V="<<V<<" rows="<<out.size()<<" min="<<*it<<" argmin="<<arg<<" exact_direct_checks="<<check<<" sieve_s="<<t_sieve<<" convolution_s="<<t_conv<<" total_s="<<secs()<<endl;
}
