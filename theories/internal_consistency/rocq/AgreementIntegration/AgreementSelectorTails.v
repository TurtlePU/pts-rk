(** The five native selector binders, including the selected variable under
    an intervening lambda. Every recursive descent reads the physical link
    stored in the original substitution clause. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticCallSyntax ArithmeticInductionSyntax
 ArithmeticNumeralDeductions ArithmeticBinaryConstructors ArithmeticSubstitutionVariableValues ArithmeticSubstitutionBinaryConstructors
 ArithmeticArgumentPruning ArithmeticShiftFunctionality ArithmeticOperationLeaves ArithmeticCallArguments.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From AgreementIntegration Require Import AgreementSelectorEvaluation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition natrow R W i:=fact R(Succ W)Natural[nc i;numeral i].
Fixpoint dots h t:=match h with 0=>t|S h=>lam dummy(dots h t)end.
Definition sel h i:=dots h(var(nc i)).
Lemma lit_ren c f:rn f(literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_rename|rewrite ArithmeticCallSyntax.pair_rename,IHc1,IHc2;reflexivity]. Qed.
Lemma nc_ren i f:rn f(nc i)=nc i.
Proof. apply lit_ren. Qed.
Lemma sort_ren a f:rn f(sort a)=sort(rn f a).
Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.
Lemma dummy_ren f:rn f dummy=dummy.
Proof. unfold dummy;rewrite sort_ren,nc_ren;reflexivity. Qed.
Lemma dots_ren h t f:rn f(dots h t)=dots h(rn f t).
Proof. induction h;cbn [dots];[reflexivity|unfold lam;rewrite ArithmeticBinaryConstructors.binary_rename,dummy_ren,IHh;reflexivity]. Qed.
Lemma sel_ren h i f:rn f(sel h i)=sel h i.
Proof. unfold sel;rewrite dots_ren;unfold var;rewrite ArithmeticArgumentPruning.unary_rename,nc_ren;reflexivity. Qed.
Lemma natrow_ren R W i f:rename_formula f(natrow R W i)=natrow(rn f R)(rn f W)i.
Proof. unfold natrow;rewrite fact_rename;cbn [map rename_term];rewrite nc_ren,ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma ident t:rn (fun i=>i)t=t.
Proof. induction t;cbn;congruence. Qed.
Definition use G R W k u s t z (D:determines G R W k u s t)(P:derives G(sub R W k u s z)):derives G(Eq z t).
Proof.
 assert(m:moves G G(fun i=>i))by(intros A h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 pose(d:=D G (fun i=>i) z m);rewrite !ident in d;apply d,P.
Qed.
Definition binder G R W k u s t (M:derives G(model W R(Succ W)))
 (body:right_result G ArithmeticBinaryConstructors.LamNode R W k u s t):
 determines G R W k u (lam dummy s)(lam dummy t).
Proof. apply(node G ArithmeticBinaryConstructors.LamNode);[exact M|apply sort_map,M|exact body]. Qed.
Lemma ignored h:forall G R W k u i,i<k+h->derives G(model W R(Succ W))->derives G(natrow R W i)->
 determines G R W(numeral k)u(sel h i)(sel h i).
Proof.
 induction h as [|h ih];intros G R W k u i lt M N.
 - intros J f z mv P;pose proof(mv _ M)as m;rewrite model_rename in m;pose proof(mv _ N)as v;rewrite natrow_ren in v.
   rewrite sel_ren,ArithmeticCallSyntax.numeral_rename in P;change (derives J(Eq z(rn f(sel 0 i))));rewrite sel_ren.
   eapply ArithmeticSubstitutionVariableValues.below_value;[exact m|exact v|apply(ArithmeticNumeralDeductions.order k (S i));lia|exact P].
 - apply binder;[exact M|]. intros J f v z mv L P.
   pose proof(mv _ M)as m;rewrite model_rename in m;pose proof(mv _ N)as nr;rewrite natrow_ren in nr.
   change (derives J(sub(rn f R)(rn f W)(Succ(rn f(numeral k)))v(rn f(sel h i))z)) in P.
   rewrite sel_ren,ArithmeticCallSyntax.numeral_rename in P;change (derives J(Eq z(rn f(sel h i))));rewrite sel_ren.
   eapply use;[apply (ih _ _ _ (S k) v i);[lia|exact m|exact nr]|exact P].
Qed.
Lemma constant h:forall G R W k u a,derives G(model W R(Succ W))->
 determines G R W k u(dots h(sort a))(dots h(sort a)).
Proof.
 induction h as [|h ih];intros G R W k u a M;[apply sort_map,M|].
 apply binder;[exact M|]. intros J f v z mv L P;pose proof(mv _ M)as m;rewrite model_rename in m.
 rewrite dots_ren,sort_ren in P|-*. eapply use;[apply ih,m|exact P].
Qed.
Lemma choose_sort h:forall G R W k a i,i=k+h->derives G(model W R(Succ W))->derives G(natrow R W i)->
 determines G R W(numeral k)(sort a)(sel h i)(dots h(sort a)).
Proof.
 induction h as [|h ih];intros G R W k a i eq M N.
 - replace i with k in * by lia;apply selected_map;assumption.
 - apply binder;[exact M|]. intros J f v z mv L P.
   pose proof(mv _ M)as m;rewrite model_rename in m;pose proof(mv _ N)as nr;rewrite natrow_ren in nr.
   change (derives J(lift(rn f R)(rn f W)(rn f(sort a))v)) in L;rewrite sort_ren in L.
   pose(e:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ m L).
   change (derives J(sub(rn f R)(rn f W)(Succ(rn f(numeral k)))v(rn f(sel h i))z)) in P.
   rewrite sel_ren,ArithmeticCallSyntax.numeral_rename in P;rewrite dots_ren,sort_ren.
   eapply use;[apply(ih _ _ _ (S k) (rn f a) i);[lia|exact m|exact nr]|].
   eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact e|apply eq_reflexivity|apply eq_reflexivity|exact P].
Qed.
Theorem choose_domain G R W x xs (M:derives G(model W R(Succ W)))(N:derives G(natrow R W 1))(X:derives G(lift R W x xs)):
 determines G R W Zero x(sel 1 1)(lam dummy xs).
Proof.
 apply binder;[exact M|]. intros J f v z mv L P.
 pose proof(mv _ M)as m;rewrite model_rename in m;pose proof(mv _ X)as X';rewrite lift_ren in X'.
 pose proof(mv _ N)as nr;rewrite natrow_ren in nr;change (derives J(sub(rn f R)(rn f W)(numeral 1)v(var(nc 1))z)) in P.
 eapply transitivity;[eapply ArithmeticSubstitutionVariableValues.selected_value;[exact m|exact nr|exact P]|].
 exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ m L X').
Qed.
Print Assumptions ignored.
Print Assumptions choose_sort.
Print Assumptions choose_domain.
