(** The body at the actual firing digit has one of the five scoped syntax
    shapes. This uses its raw scope certificate before terminal typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticReadbackParallelLeaves ArithmeticProjectedRawInput ArithmeticHornCases ArithmeticScopeConstructors ArithmeticScopeClauseViews
 ArithmeticHornProofs ArithmeticClauseArguments ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticGreedyReturningApplication ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedHigherFiringShapes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews
 ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation lam:=(binary TLam). Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Definition atom G W R n t X v (use:forall J g a,mv G J g->derives J (Eq (rn g t)(leaf v a))->derives J (rename_formula g X)):
 branch (leaf_clause v) G W R (Succ W)(invoke Scope [n;t]) X.
Proof.
 unfold branch;rewrite leaf_size;unfold raise.
 match goal with |-derives (?A::?C) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W A);
 pose proof (ArithmeticClauseArguments.argument (A::C) (leaf_clause v) R (Succ W) Scope [Var 0;unary (leaf_tag v)(Var 1)] [n;t] 1 (leaf_head v) (here _ _)) as eq end.
 rewrite leaf_size in eq;cbn [nth] in eq;eapply (use _ _ (Var 1) m);apply symmetry;exact eq.
Qed.
Definition compound G W R n t X k (use:forall J g a b,mv G J g->derives J (Eq (rn g t)(binary (tag k)a b))->derives J (rename_formula g X)):
 branch (node_clause k) G W R (Succ W)(invoke Scope [n;t]) X.
Proof.
 unfold branch;rewrite node_size;unfold raise.
 match goal with |-derives (?A::?C) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W A);
 pose proof (ArithmeticClauseArguments.argument (A::C) (node_clause k) R (Succ W) Scope [Var 0;binary(tag k)(Var 1)(Var 2)] [n;t] 1 (node_head k) (here _ _)) as eq end.
 rewrite node_size in eq;cbn [nth] in eq;eapply (use _ _ (Var 1)(Var 2) m);apply symmetry;exact eq.
Qed.
Definition cases G n t X (s:sc G n t)
 (l:forall J g v a,mv G J g->derives J (Eq (rn g t)(leaf v a))->derives J (rename_formula g X))
 (b:forall J g k a c,mv G J g->derives J (Eq (rn g t)(binary (tag k)a c))->derives J (rename_formula g X)):derives G X.
Proof.
 destruct s as [W [R [mm sh]]];eapply checker;[|exact mm|eapply and_left;exact sh|eapply and_right;exact sh].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G W R (Succ W)(invoke Scope[n;t])X).
 repeat split;first [eapply (atom _ _ _ _ _ _ false);intros;eapply l;eassumption|eapply (atom _ _ _ _ _ _ true);intros;eapply l;eassumption|
 eapply (compound _ _ _ _ _ _ PiNode);intros;eapply b;eassumption|eapply (compound _ _ _ _ _ _ LamNode);intros;eapply b;eassumption|eapply (compound _ _ _ _ _ _ AppNode);intros;eapply b;eassumption|exact tt].
Qed.
Theorem firing G p n f a z X (s:sc G n f)(h:derives G (beta p f a z))
 (l:forall J g A v c,mv G J g->derives J (Eq (rn g f)(lam A (leaf v c)))->derives J (rename_formula g X))
 (b:forall J g A k t u,mv G J g->derives J (Eq (rn g f)(lam A (binary (tag k)t u)))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticGreedyReturningApplication.open_beta G p f a z X h);intros J g A u m hd raw.
 pose (su:=ArithmeticCapturedBetaEndpoint.body_scope J (rn g n)(rn g f) A u (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m s)hd).
 eapply (cases J (Succ(rn g n))u _ su).
 - intros L q v c mq leaf0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof (mq _ hd) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticEquality.rename_term_comp in eq.
   eapply (l L (fun i=>q(g i))(rn q A)v c (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mq));eapply transitivity;[exact eq|apply binary_equal;[apply eq_reflexivity|exact leaf0]].
 - intros L q k t h0 mq node;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof (mq _ hd) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticEquality.rename_term_comp in eq.
   eapply (b L (fun i=>q(g i))(rn q A)k t h0 (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mq));eapply transitivity;[exact eq|apply binary_equal;[apply eq_reflexivity|exact node]].
Qed.
End ArithmeticFusedHigherFiringShapes.
Print Assumptions ArithmeticFusedHigherFiringShapes.firing.
