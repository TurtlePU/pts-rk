From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Matrix Sequent Rule Proposition Sheet Ports Specialize Use.
Import Core CommonCodes Structural ListNotations.
Lemma method_rank args j : rank(entry args j)<=2.
Proof. induction args as [|i args ih];[exact (le_S _ _ (le_n _))|change(Nat.max 2(rank(entry args j))<=2);lia]. Qed.
Lemma contract_rank ws : forall a,rank a<=3 -> rank(Specialize.contract ws a)<=3.
Proof.
 induction ws as [|[args j] ws ih];intros a h;[exact h|].
 apply ih;change(Nat.max (S(rank(entry args j))) (rank a)<=3);pose proof(method_rank args j);lia.
Qed.
Lemma nonempty {q}(p:sheet q) : length(labels p)>0.
Proof. destruct p;simpl;lia. Qed.
Section Output.
Variable f:E.pformula.
Variable tree:sheet([],negative f).
Definition names := labels tree.
Definition rules := layout tree 0.
Definition Kdir := K names rules.
Definition tdir := proj1_sig(compiled tree).
Theorem typing : Typed ε tdir Kdir.
Proof. exact(proj2_sig(compiled tree)). Qed.
Theorem formed : Typed ε Kdir(𝓤 3).
Proof.
 pose proof(signature_formed(length names)(Specialize.contract rules(col 0)))as h.
 pose proof(contract_rank rules (col 0) ltac:(cbn;lia))as bound.
 assert(pos:length names>0)by apply nonempty.
 unfold Kdir,K. replace 3 with(Nat.max (S(Nat.max(S(match length names with 0=>0|S _=>1 end))0)) (rank(Specialize.contract rules(col 0)))) by
   (destruct(length names);simpl in pos;lia).
 exact h.
Qed.
Variable closed:Scope.formula_scope 0(negative f).
Lemma root : sentence(label names 0)=negative f.
Proof.
 apply eq_trans with(sentence([],negative f));[f_equal;apply(head tree names 0);intros i q hi;
   exact(nth_error_nth _ _ fallback hi)|apply no_added_binder,closed].
Qed.
Definition specialize em := Use.specialize em names rules (public tree) f root.
Definition attacker em := Use.attack em names rules (public tree) f root.
Theorem application em p w accepts :
 Typed ε (app(proj1_sig(attacker em p w accepts))tdir)Bottom.
Proof. apply(arrow_application _ _ _ _ _ (proj2_sig(attacker em p w accepts))),typing. Qed.
End Output.
Print Assumptions typing.
Print Assumptions formed.
Print Assumptions application.
