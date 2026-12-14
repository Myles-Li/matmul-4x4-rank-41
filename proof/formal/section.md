# Six tensors and a cyclic space of dimension seven

This chapter explains the construction in the formal proof after the [reflected comparison](reflection.md). We give the argument because it avoids a point count on a curve. All dimensions are vector space dimensions over $\mathbb C$.

## The fixed section

Write $O,K,J$ for the three four-dimensional spaces in the [notation guide](../guide.md). The first slot $L\subset\operatorname{Hom}(K,O)$ has dimension fourteen. We have a fixed $q\in K^*$, $q\ne0$, for which $a q\in L$ for every $a\in O$. Put $H=\ker q$. The radial covector $y$ is independent of $q$. Complete $y,q$ to a basis $y,q,d,e$ of $K^*$. In Lean the last two vectors come from the reflected orientation.

We use the [simultaneous equations](system.md). The coefficient space $S$ has dimension five. The correction takes values in a line, so a functional nonzero on that line gives a map $p:S\to K$. This map is onto. For a tensor $T:K^*\to S$ in the nine-dimensional system, $pT$ is symmetric, and $T\mapsto pT$ is injective on the system. Define


$$
Y=\{T:Tq=0\},\qquad N=\{T\in Y:Ty=0\},\qquad S_0=\{Ty:T\in Y\}.
$$


The fixed section argument gives $\dim N=2$. Its nonzero tensors have rank two. Indeed evaluation of the paired input at a covector $c$ gives its two contracted rows. Under the local identification these rows represent $Tc$. Their common kernel contains $\langle y,q\rangle$, and a larger kernel would put the two input matrices on a common column line.

We will use a fact about maximal rank twice. Let $A_c$ be evaluation at $c$ on a fixed linear space of tensors. Suppose $A_y$ has maximal rank. If $A_y T=0$, then for every $c$ there are $U,B$ in the space with


$$
A_y U=A_c T,\qquad A_y B=A_c U.
$$


To see the first inclusion, choose a complement of $\ker A_y$. For general $t$, $A_c-tA_y$ is injective on this complement. If $A_cT$ is outside the image of $A_y$, adjoining it gives one more independent column for general $t$, by the leading coefficient of a minor. Yet it belongs to the image of $A_c-tA_y$. This is impossible. For the second inclusion use the same minor argument with $A_cU=(A_c-tA_y)(U+tT)$.

The fixed space on which we impose maximal rank consists of all compatible tensors killing $q$, before choosing the local coefficient space. We can also prescribe any set of vanishing coordinates of a carried word. These are finitely many linear conditions, and we impose maximal rank for all the resulting spaces at once. In the unrestricted case both lifts of $T\in N$ belong to $Y$. In fact $Uy=Tc$ lies in $S$. For a compatible tensor, membership of its value at $y$ in $S$ suffices for all its values to belong to $S$, by interchange of the two contractions and closure of the correction line. Apply the same argument to $By=Uc$. See `NineMotion`, `NineLayer` and `TwvChain`.

## The dimensions on the section

The image of $pT$ lies in $H$ for $T\in Y$, by symmetry. Thus all $Tc$ lie in the four-space $p^{-1}H$. Let $W=S_0\cap\ker(yp)$, where $yp$ means $s\mapsto y(p(s))$.

The maps $N\to W$ given by $T\mapsto Td,Te$ have every nontrivial linear combination injective. Membership in $S_0$ follows from the first lift, and $y(p(Tc))=c(p(Ty))=0$. Injectivity follows from the common kernel calculation. Their images together span at least three dimensions. Otherwise the two maps would be isomorphisms onto a two-space, and the quotient of the maps would have an eigenvector.

The second lift shows that $S_0$ is larger than $W$. Choose $0\ne T\in N$ and $c$ with $c(p(Tc))\ne0$. Such a $c$ exists by injectivity and polarization. Then


$$
y(p(By))=y(p(Uc))=c(p(Uy))=c(p(Tc))\ne0.
$$


Consequently $\dim W=3$, $S_0=p^{-1}H$ and $\dim Y=4+2=6$. In particular **every** evaluation of $Y$ takes values in $S_0$. The corresponding declarations are in `NineCorners`, `NineFaces` and `NineSix`.

## Correcting two lifts

Write $L_0,D,E:Y\to S_0$ for evaluation at $y,d,e$. The map


$$
\Delta:N\oplus N\to W,\qquad (a,b)\mapsto Ea-Db
$$


is onto by the pencil argument. Its kernel is a line. Choose a generator $(a,b)$. The two vectors form a basis of $N$, since a relation between them would give a nonzero member of $N$ killed by a nontrivial combination of $D,E$.

Choose linear lifts $P,Q:Y\to Y$ with $L_0P=D,\ L_0Q=E$. For $u\in Y$ the difference $EPu-DQu$ lies in $W$. Applying $yp$ gives $e(p(ud))-d(p(ue))=0$. A linear right inverse of $\Delta$ therefore corrects $P,Q$ by maps to $N$ so that $EP=DQ$.

Put $X=Y\oplus\mathbb C$, $z=(0,1)$, and let $\pi$ be projection to $Y$. Set


$$
R(u,t)=Pu+ta,\qquad S'(u,t)=Qu+tb.
$$


Now $PS'-QR$ has image in $N$. Write it as $i\,b-j\,a$ for two scalar linear forms on $X$. Define


$$
A=(R,i),\qquad B=(S',j).
$$


Then $L_0\pi A=D\pi,\ L_0\pi B=E\pi$, and $\pi(AB-BA)=0$. These are the two successive corrections in `NineAdjustment` and `NineCyclic`.

The vector $z$ generates $X$ under $A,B$. Indeed an invariant space containing $z$ projects to a space $U\subset Y$ containing $a,b$, hence $N$. We have $DU,EU\subset L_0 U$. In particular $W=DN+EN\subset L_0 U$. As $N\subset U$, every tensor of $Y$ whose $y$-value lies in $L_0 U$ belongs to $U$. All evaluations of $U$ lie in $L_0 U$ by the basis decomposition. The first lift $U_1$ of the tensor used in the polarization argument has $U_1 y=Tc\in L_0 U$. Hence $U_1 c\in L_0 U$ lies outside $W$. This proves $L_0 U=S_0$ and $U=Y$. The original invariant space also contains $\ker\pi=\mathbb Cz$, proving generation.

## Why the operators commute

Write $AB-BA=z\ell$, meaning the map $u\mapsto\ell(u)z$. We claim $\ell(A^m B^j z)=0$ for all nonnegative $m,j$. Induct on $m$, with all $j$ allowed. The earlier vanishings let $B$ pass through $A^k$ on $B^l z$ for $k\le m$, by repeated use of the commutator identity. Consider the $m+2$ numbers


$$
f_k=\operatorname{tr}(A^k B A^{m+1-k}B^j),\qquad 0\le k\le m+1.
$$


Consecutive differences are $\ell(A^{m-k} B^j A^k z)=\ell(A^m B^j z)$. The endpoints agree by cyclic invariance of trace. Characteristic zero gives the claim, including the base case. It follows that the span of the ordered words $A^mB^jz$ is stable under both operators. By generation this span is $X$, so $\ell=0$.

Define a linear action $C:K^*\to\operatorname{End}(X)$ by $C_y=1,\ C_q=0,\ C_d=A,\ C_e=B$. We have proved


$$
C_aC_b=C_bC_a,\qquad (\pi C_a x)y=(\pi x)a,\qquad \pi z=0.
$$


The trace argument and passage to coordinates are checked in `TwvTraceWords`, `NineTrace`, `NineAction` and `NineRealize`. The extra coordinate has produced a cyclic space of dimension seven. The [next step](envelope.md) uses it to bound actual second-input matrices.
