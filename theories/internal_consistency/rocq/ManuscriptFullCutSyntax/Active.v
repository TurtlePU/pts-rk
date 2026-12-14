(** Serializability of the active full replacement. Recover the offset's
    genuine output scope in private storage, then pay the Code query using
    only the visible depth and output term at the prescribed board. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds ArithmeticAdditionCancellation
 ArithmeticScopePolynomialRecovery ArithmeticCallSyntax ArithmeticCallArguments ArithmeticOffsetShiftProgram
 ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticTermTowerBounds.
From ManuscriptFullCutSyntax Require Bank.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw V R:=(model V R(Succ V)).
Local Abbreviation row V R:=(fact R(Succ V)).
Local Abbreviation offset U K k s t:=(ArithmeticOffsetShiftProgram.fact K(Succ U)Zero k s t).
Local Abbreviation graph Q S U K:=(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)).
Definition mid n u:=ArithmeticScopePolynomialRecovery.capacity(invoke Scope[n;u]).
Lemma mid_ren n u f:rn f(mid n u)=mid(rn f n)(rn f u).
Proof. unfold mid;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Theorem serialize G B V R X P n u (src:derives G(raw V R))(dst:derives G(raw X P))
 (fee:le G(Workspace.price B)X)(dn:le G n B)(du:le G u B)(sc:derives G(row V R Scope[n;u])):
 derives G(row X P Code[u]).
Proof.
 pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(mid(Var 0)(Var 1)))
   (fun i=>match i with 0=>n|_=>u end)B ltac:(vm_compute;lia)ltac:(intros [];assumption))as bill.
 unfold mid in bill;rewrite ArithmeticSerializationBounds.limit_subst,ArithmeticScopePolynomialRecovery.capacity_subst,
  ArithmeticCallSyntax.invoke_subst in bill.
 change(le G(ArithmeticSerializationBounds.limit(mid n u))(Workspace.price B))in bill.
 pose(cash:=transitive _ _ _ _ bill fee).
 eapply(OriginalPackets.at_model G(mid n u));intros J f T m _ tmp;rewrite mid_ren in tmp.
 pose proof(m _ src)as s;pose proof(m _ dst)as r;rewrite model_rename in s,r.
 pose proof(m _ sc)as scope;rewrite fact_rename in scope;cbn [map]in scope.
 pose proof(m _ cash)as sz;cbn [rename_formula]in sz;rewrite ArithmeticSerializationBounds.limit_rename,mid_ren in sz.
 pose(compact:=ArithmeticScopePolynomialRecovery.recover J _ _ _ _ _ _ _ s tmp(reflexive _ _)scope(reflexive _ _)).
 rewrite fact_rename;exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ tmp r sz compact).
Qed.
Lemma completion_ren V f:rn f(Recover.completion V)=Recover.completion(rn f V).
Proof. unfold Recover.completion,Recover.images;cbn [rename_term];rewrite ArithmeticInterchangeCarrier.limit_rename,
 ArithmeticOffsetScopeOperations.limit_rename,!ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.

Theorem offset_code G B V R Q S U K X P n k s u
 (src:derives G(raw V R))(physical:derives G(raw Q S))(offsets:derives G(graph Q S U K))(dst:derives G(raw X P))
 (fee:le G(Workspace.price B)X)(kv:le G k V)(depth:le G(Add n k)B)(active:le G u B)
 (sc:derives G(row V R Scope[n;s]))(actual:derives G(offset U K k s u)):
 derives G(row X P Code[u]).
Proof.
 eapply(OriginalPackets.at_model G(Recover.completion V));intros J f T m _ tmp;rewrite completion_ren in tmp.
 pose proof(m _ src)as base;pose proof(m _ physical)as r;pose proof(m _ dst)as out;rewrite model_rename in base,r,out.
 pose proof(m _ offsets)as edges;rewrite ArithmeticOffsetShiftProgram.model_rename in edges.
 pose proof(m _ actual)as hit;rewrite ArithmeticOffsetShiftProgram.fact_rename in hit.
 pose proof(m _ sc)as scope;rewrite fact_rename in scope.
 pose(pr:=Recover.from_scope J _ _ _ _ _ _ _ _ (rn f n) Zero(rn f k)(rn f s)(rn f u)
  base r edges tmp(reflexive _ _)(m _ kv)(zero _ _)scope hit).
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;unfold Workspace.price in paid;
 rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 rewrite fact_rename;exact(serialize J _ _ _ _ _ _ _ tmp out paid(m _ depth)(m _ active)(and_left _ _ _ pr)).
Qed.
Definition raised U K k root u:=Or(And(Eq k Zero)(Eq root u))(offset U K k root u).
Theorem code G B V R Q S U K X P n k root u
 (src:derives G(raw V R))(physical:derives G(raw Q S))(offsets:derives G(graph Q S U K))(dst:derives G(raw X P))
 (fee:le G(Workspace.price B)X)(kv:le G k V)(depth:le G(Add n k)B)(active:le G u B)
 (sc:derives G(row V R Scope[n;root]))(actual:derives G(raised U K k root u)):
 derives G(row X P Code[u]).
Proof.
 eapply or_elim;[exact actual| |].
 - pose(h:=here G(And(Eq k Zero)(Eq root u))).
   pose(scope:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)(and_right _ _ _ h)(under _ _ _ sc)).
   exact(serialize _ _ _ _ _ _ _ _ (under _ _ _ src)(under _ _ _ dst)(under _ _ _ fee)
    (under _ _ _(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)depth))(under _ _ _ active)scope).
 - exact(offset_code _ _ _ _ _ _ _ _ _ _ _ _ _ _ (under _ _ _ src)(under _ _ _ physical)(under _ _ _ offsets)
    (under _ _ _ dst)(under _ _ _ fee)(under _ _ _ kv)(under _ _ _ depth)(under _ _ _ active)
    (under _ _ _ sc)(here _ _)).
Qed.
Print Assumptions serialize.
Print Assumptions code.
