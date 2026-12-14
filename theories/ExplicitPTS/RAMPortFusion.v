From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetControl NetPortSymbols RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortBox RAMPortForeign RAMPortGraft.
Import ListNotations.
Set Universe Polymorphism.
Lemma rename_twice {S T U A:Set}(i:S->T)(j:T->U)(t:term S A):rename j(rename i t)=rename(fun x=>j(i x))t.
Proof. induction t using terms;cbn;[reflexivity|f_equal;rewrite map_map;induction H;cbn;congruence]. Qed.
Lemma place_twice {S T U A:Set}(i:S->T)(j:T->U)(g:graph S A):place j(place i g)=place(fun x=>j(i x))g.
Proof. induction g;cbn;rewrite ?rename_twice,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma join_foreign {S T A B:Set}(i:NetPortSymbols.symbol->S)(j:S->T)(f:nat->term S A)(connect:A->term T B)t o:
 graft j connect(open_region i f t o)=open_region(fun h=>j(i h))(fun k=>sub_term connect(rename j(f k)))t(sub_term connect(rename j o)).
Proof. unfold graft,open_region,body;rewrite plugging,graph_comp,place_twice;apply graph_ext;now intros []. Qed.
Lemma graft_equation {S T A B:Set}(j:S->T)(f:A->term T B)(x y:term S A):graft j f(equation x y)=equation(sub_term f(rename j x))(sub_term f(rename j y)). Proof. reflexivity. Qed.
