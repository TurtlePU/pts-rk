(** Literal variable-bounded predicate-only graphs for arithmetic expressions.
    Every arithmetic intermediate is an explicit bounded witness. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
Module ArithmeticTermGraphs.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Fixpoint graph w(rho:nat->nat)t z:pformula:=match t with
 |Var i=>Atom(PEq(rho i)z)|Zero=>Atom(PZero z)
 |Succ t=>PEx w(PAnd(graph(S w)(fun i=>S(rho i))t 0)(Atom(PSucc 0(S z))))
 |Add s t=>PEx w(PEx(S w)(PAnd(graph(S(S w))(fun i=>S(S(rho i)))s 1)
   (PAnd(graph(S(S w))(fun i=>S(S(rho i)))t 0)(Atom(PAdd 1 0(S(S z)))))))
 |Mul s t=>PEx w(PEx(S w)(PAnd(graph(S(S w))(fun i=>S(S(rho i)))s 1)
   (PAnd(graph(S(S w))(fun i=>S(S(rho i)))t 0)(Atom(PMul 1 0(S(S z)))))))
 |Exp t=>PEx w(PAnd(graph(S w)(fun i=>S(rho i))t 0)(Atom(PExp 0(S z))))
 end.
Fixpoint cap(v:nat->nat)t:=match t with
 |Var i=>v i|Zero=>0|Succ t=>Nat.max(S(term_value v t))(cap v t)
 |Add s t=>Nat.max(term_value v s+term_value v t)(Nat.max(cap v s)(cap v t))
 |Mul s t=>Nat.max(term_value v s*term_value v t)(Nat.max(cap v s)(cap v t))
 |Exp t=>Nat.max(2^(term_value v t))(cap v t)end.
Lemma value_below_cap t v:term_value v t<=cap v t.
Proof. destruct t;cbn [term_value cap];lia. Qed.
Theorem graph_sound t:forall w rho z v,
 holds v(embed(graph w rho t z))->term_value(fun i=>v(rho i))t=v z.
Proof.
 induction t;intros w rho z v H;cbn [graph embed embed_atom BEx holds term_value shift_term rename_term] in H|-*.
 - exact H.
 - symmetry;exact H.
 - destruct H as[x[Hx[HG HE]]].
   pose proof(IHt(S w)(fun i=>S(rho i))0(extend x v)HG)as HT;cbn [extend term_value] in HT,HE;congruence.
 - destruct H as[x[Hx[y[Hy[HS[HT HE]]]]]].
   pose proof(IHt1(S(S w))(fun i=>S(S(rho i)))1(extend y(extend x v))HS)as ES.
   pose proof(IHt2(S(S w))(fun i=>S(S(rho i)))0(extend y(extend x v))HT)as ET.
   cbn [extend term_value] in ES,ET,HE;congruence.
 - destruct H as[x[Hx[y[Hy[HS[HT HE]]]]]].
   pose proof(IHt1(S(S w))(fun i=>S(S(rho i)))1(extend y(extend x v))HS)as ES.
   pose proof(IHt2(S(S w))(fun i=>S(S(rho i)))0(extend y(extend x v))HT)as ET.
   cbn [extend term_value] in ES,ET,HE;congruence.
 - destruct H as[x[Hx[HG HE]]].
   pose proof(IHt(S w)(fun i=>S(rho i))0(extend x v)HG)as HT;cbn [extend term_value] in HT,HE;congruence.
Qed.
Theorem graph_complete t:forall w rho z v,
 cap(fun i=>v(rho i))t<=v w->term_value(fun i=>v(rho i))t=v z->
 holds v(embed(graph w rho t z)).
Proof.
 induction t;intros w rho z v HC HE;
 cbn [graph embed embed_atom BEx holds term_value shift_term rename_term] in *.
 - exact HE.
 - symmetry;exact HE.
 - exists(term_value(fun i=>v(rho i))t);cbn [term_value extend].
   pose proof(value_below_cap t(fun i=>v(rho i)));cbn [cap] in HC.
   split;[lia|];split;[apply IHt;[cbn [extend];lia|reflexivity]|exact HE].
 - exists(term_value(fun i=>v(rho i))t1);cbn [term_value extend].
   pose proof(value_below_cap t1(fun i=>v(rho i)))as H1.
   pose proof(value_below_cap t2(fun i=>v(rho i)))as H2;cbn [cap] in HC.
   split;[lia|];exists(term_value(fun i=>v(rho i))t2);cbn [term_value extend].
   repeat split;try lia;[apply IHt1|apply IHt2];cbn [extend];try lia;reflexivity.
 - exists(term_value(fun i=>v(rho i))t1);cbn [term_value extend].
   pose proof(value_below_cap t1(fun i=>v(rho i)))as H1.
   pose proof(value_below_cap t2(fun i=>v(rho i)))as H2;cbn [cap] in HC.
   split;[lia|];exists(term_value(fun i=>v(rho i))t2);cbn [term_value extend].
   repeat split;try lia;[apply IHt1|apply IHt2];cbn [extend];try lia;reflexivity.
 - exists(term_value(fun i=>v(rho i))t);cbn [term_value extend].
   pose proof(value_below_cap t(fun i=>v(rho i)));cbn [cap] in HC.
   split;[lia|];split;[apply IHt;[cbn [extend];lia|reflexivity]|exact HE].
Qed.
Theorem graph_exact t w rho z v:cap(fun i=>v(rho i))t<=v w->
 (holds v(embed(graph w rho t z))<->term_value(fun i=>v(rho i))t=v z).
Proof. intro HC;split;[apply graph_sound|apply graph_complete;exact HC]. Qed.
End ArithmeticTermGraphs.
Print Assumptions ArithmeticTermGraphs.graph_sound.
Print Assumptions ArithmeticTermGraphs.graph_complete.
