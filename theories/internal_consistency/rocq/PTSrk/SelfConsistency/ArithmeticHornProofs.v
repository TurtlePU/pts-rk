(** Finite schematic arithmetic clauses and their finite proof tables.
    The program is data: a finite list of arithmetic expressions and guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTraceSyntax.
Import ListNotations.
Module ArithmeticHornProofs.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Inductive constraint:=Equal:term->term->constraint|LessEq:term->term->constraint.
Definition constraint_formula g:=match g with Equal s t=>TEq s t|LessEq s t=>TLe s t end.
Definition satisfies v g:=holds v(functional(constraint_formula g)).
Record clause:={head:term;premises:list term;guards:list constraint}.
Definition program:=list clause.
Definition step(P:program)(R:nat->Prop)x:=exists c v,
 In c P /\ term_value v(head c)=x /\ Forall(satisfies v)(guards c) /\
 Forall(fun t=>R(term_value v t))(premises c).
Lemma step_mono P R S x:(forall y,R y->S y)->step P R x->step P S x.
Proof.
 intros H[c[v[HC[HX[HG HP]]]]];exists c,v;repeat split;try assumption.
 eapply Forall_impl;[|exact HP];intros t HT;apply H,HT.
Qed.
Inductive derived(P:program):nat->Prop:=
 |use_clause c v:In c P->Forall(satisfies v)(guards c)->
   derived_list P(map(term_value v)(premises c))->derived P(term_value v(head c))
with derived_list(P:program):list nat->Prop:=
 |derived_nil:derived_list P[]
 |derived_cons x xs:derived P x->derived_list P xs->derived_list P(x::xs).
Scheme derived_mut:=Induction for derived Sort Prop
 with derived_list_mut:=Induction for derived_list Sort Prop.
Combined Scheme proofs_induction from derived_mut,derived_list_mut.
Inductive ledger(P:program):list nat->Prop:=
 |ledger_nil:ledger P[]
 |ledger_snoc xs x:ledger P xs->step P(fun y=>In y xs)x->ledger P(xs++[x]).
Lemma ledger_append P xs ys:ledger P xs->ledger P ys->ledger P(xs++ys).
Proof.
 intros HX HY;induction HY.
 - rewrite app_nil_r;exact HX.
 - rewrite app_assoc;apply ledger_snoc;[exact IHHY|].
   eapply step_mono;[|exact H];intros y Hy;apply in_or_app;right;exact Hy.
Qed.
Lemma derives_list_forall P xs:derived_list P xs<->Forall(derived P)xs.
Proof. split;intro H;induction H;constructor;assumption. Qed.
Theorem ledger_sound P xs:ledger P xs->forall x,In x xs->derived P x.
Proof.
 intro H;induction H;intros y Hy;[contradiction|].
 apply in_app_iff in Hy as[Hy|[<-|HF]];[apply IHledger,Hy| |contradiction].
 destruct H0 as[c[v[HC[<- [HG HP]]]]];apply use_clause;try assumption.
 apply derives_list_forall,Forall_forall;intros z HZ;apply in_map_iff in HZ as[t[<- HT]].
 apply IHledger;apply Forall_forall with(x:=t)in HP;assumption.
Qed.
Theorem ledger_complete P:
 (forall x,derived P x->exists xs,ledger P xs /\ In x xs) /\
 (forall ys,derived_list P ys->exists xs,ledger P xs /\ incl ys xs).
Proof.
 apply proofs_induction.
 - intros c v HC HG HP[xs[HX HM]];exists(xs++[term_value v(head c)]);split.
   + apply ledger_snoc;[exact HX|];exists c,v;repeat split;try assumption.
     apply Forall_forall;intros t HT;apply HM,in_map,HT.
   + apply in_or_app;right;left;reflexivity.
 - exists[];split;[constructor|intros x H;contradiction].
 - intros x ys HD[xs[HX Hx]]HY[zs[HZ HM]];exists(xs++zs);split;[apply ledger_append;assumption|].
   intros y[<-|Hy];apply in_or_app;[left;exact Hx|right;apply HM,Hy].
Qed.
Definition rows P f n:=forall i,i<n->step P(fun y=>exists j,j<i /\ f j=y)(f i).
Lemma rows_extend P f n:rows P f n->step P(fun y=>exists j,j<n /\ f j=y)(f n)->rows P f(S n).
Proof. intros HR HN i Hi;destruct(Nat.eq_dec i n)as[->|H];[exact HN|apply HR;lia]. Qed.
Theorem rows_sound P f n:rows P f n->forall i,i<n->derived P(f i).
Proof.
 intros HR;induction n as[|n IH];intros i Hi;[lia|].
 destruct(Nat.eq_dec i n)as[->|HN];[|apply IH;[intros j Hj;apply HR;lia|lia]].
 destruct(HR n ltac:(lia))as[c[v[HC[<- [HG HP]]]]];apply use_clause;try assumption.
 apply derives_list_forall,Forall_forall;intros z HZ;apply in_map_iff in HZ as[t[<- HT]].
 apply Forall_forall with(x:=t)in HP;[|exact HT].
 destruct HP as[j[HJ EJ]];rewrite <-EJ;apply IH;[intros k Hk;apply HR;lia|exact HJ].
Qed.
Theorem ledger_rows P xs:ledger P xs->rows P(fun i=>nth i xs 0)(length xs).
Proof.
 intro H;induction H;[intros i Hi;cbn [length] in Hi;lia|].
 intros i Hi;rewrite length_app in Hi;cbn [length] in Hi.
 destruct(Nat.lt_ge_cases i(length xs))as[HL|HG].
 - rewrite app_nth1 by exact HL;eapply step_mono;[|apply IHledger,HL].
   intros y[j[HJ E]];exists j;split;[exact HJ|rewrite app_nth1 by lia;exact E].
 - assert(Ei:i=length xs)by lia;subst i;rewrite nth_middle.
   eapply step_mono;[|exact H0];intros y HY.
   apply In_nth with(d:=0)in HY as[j[HJ E]];exists j;split;[exact HJ|rewrite app_nth1 by exact HJ;exact E].
Qed.
End ArithmeticHornProofs.
Print Assumptions ArithmeticHornProofs.ledger_complete.
Print Assumptions ArithmeticHornProofs.rows_sound.
