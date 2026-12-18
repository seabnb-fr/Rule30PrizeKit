/* dump diagonals 0..N of rule/side over t in [0,T) as rows of 0/1 chars */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){int rule=atoi(argv[1]);char side=argv[2][0];int N=atoi(argv[3]);long T=atol(argv[4]);
int lut[8];for(int k=0;k<8;k++)lut[k]=(rule>>k)&1;
uint8_t*bg=malloc(T),*a=malloc(T),*b=malloc(T),*c=malloc(T);bg[0]=0;for(long t=1;t<T;t++)bg[t]=lut[7*bg[t-1]];
memcpy(a,bg,T);memcpy(b,bg,T);
for(int n=0;n<=N;n++){c[0]=(n==0);
 if(side=='L')for(long t=1;t<T;t++)c[t]=lut[4*a[t-1]+2*b[t-1]+c[t-1]];else for(long t=1;t<T;t++)c[t]=lut[4*c[t-1]+2*b[t-1]+a[t-1]];
 for(long t=0;t<T;t++)putchar('0'+c[t]);putchar('\n');uint8_t*tmp=a;a=b;b=c;c=tmp;}
return 0;}
