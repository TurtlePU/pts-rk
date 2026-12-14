(** A variable or sort operand is fixed in the original last observation.
    A returned function can then fire at any grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeAgreement
 ArithmeticParallelPassNodeView ArithmeticParallelPassFunctionality ArithmeticParallelPassEffect ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalConstructors ArithmeticApplicationResidualCases ArithmeticGuardedUnitHistory ArithmeticFusedHigherUnitApplication ArithmeticFusedHigherScopedLeaf
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticFusedZeroHead ArithmeticProjectedRawInput ArithmeticScopeViews ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedHigherUnitLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation leaf b a:=(unary (ArithmeticNormalConstructors.leaf_tag b) a). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition stationary G v p n a z (pm:derives G (frame p))(run:derives G (obs p n (leaf v a) z)):derives G (Eq (leaf v a) z).
Proof.
 eapply ArithmeticParallelPassFunctionality.split_obs;[exact pm|exact run|apply imp_intro,here|].
 intros J f move k x y eq;apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct J (ArithmeticNormalConstructors.leaf_tag v)(tag k));[destruct v,k;discriminate|].
 rewrite ArithmeticArgumentPruning.unary_rename in eq;exact eq.
Defined.
Definition sweep G v p s n a u z V A b name (pm:derives G (frame p))(sm:derives G (frame s))(root:derives G (obs p n u z))
 (shape:derives G (Eq u (app a (leaf v name))))(op:derives G (obs s n a V))(head:derives G (Eq V(lam A b))):
 derives G (contracted p b (leaf v name) z).
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p AppNode n a (leaf v name) z);
 [eapply ArithmeticParallelPassNodeView.node;[exact pm|eapply ArithmeticParallelPassNodeAgreement.input;[exact shape|exact root]]|].
 intros J f move F X point;rewrite contracted_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof (move _ pm) as m0;rewrite frame_rename in m0;pose proof (move _ sm) as m1;rewrite frame_rename in m1.
 pose proof (move _ op) as o1;rewrite obs_rename in o1;pose proof (move _ head) as hd;cbn [rename_formula] in hd;rewrite binary_rename in hd.
 pose (left:=ArithmeticParallelPassFunctionality.observed J _ _ _ _ _ _ m0 m1 (and_left _ _ _ point) o1).
 pose proof (and_left _ _ _ (and_right _ _ _ point)) as right;rewrite ArithmeticArgumentPruning.unary_rename in right.
 pose (fixed:=stationary J v _ _ _ X m0 right).
 eapply ArithmeticFusedHigherUnitApplication.fire;[exact hd|eapply ArithmeticParallelPassEffect.transport;[exact left|apply symmetry;exact fixed|exact (and_right _ _ _ (and_right _ _ _ point))]].
Defined.
Definition right_scope G n x a v name (src:sc G n x)(eq:derives G (Eq x(app a (leaf v name)))):sc G n (leaf v name).
Proof.
 destruct src as [W [R [m r]]];exists W,R;split;[exact m|].
 assert (t:derives G (fact R (Succ W) Scope [n;app a (leaf v name)])) by (eapply ArithmeticFactTransport.transport;[|exact r];split;[apply eq_reflexivity|split;[exact eq|exact tt]]).
 exact (and_right _ _ _ (ArithmeticScopeViews.node_children G AppNode _ _ _ _ _ m t)).
Defined.
Theorem captured G v P p q s n r z F V k x f a name A b X (mp:derives G (conditions P))(pm:derives G (frame p))(sm:derives G (frame s))
 (run:derives G (ArithmeticApplicationResidualCases.capture p q s n r z F V k x f a))(unit:derives G (Eq k (Succ Zero)))
 (shape:derives G (Eq x (app a (leaf v name))))(normal:derives G (nf P n V))(head:derives G (Eq V(lam A b)))(scope:sc G n x)
 (use:forall J g N,mv G J g->derives J (conditions N)->derives J (nf N (rn g n)(rn g z))->derives J (rename_formula g X)):derives G X.
Proof.
 pose (path:=and_right _ _ _ (and_right _ _ _ run)).
 pose (root:=ArithmeticGuardedUnitHistory.named G p n x z k unit (and_left _ _ _ path)).
 pose (op:=ArithmeticGuardedUnitHistory.named G s n a V k unit (and_right _ _ _ (and_right _ _ _ path))).
 pose (sub:=sweep G v p s n a x z V A b name pm sm (or_right _ _ _ root)shape (or_right _ _ _ op)head).
 assert (nv:derives G (nf P n (lam A b))) by (eapply ArithmeticFactTransport.transport;[|exact normal];split;[apply eq_reflexivity|split;[exact head|exact tt]]).
 eapply ArithmeticFusedHigherScopedLeaf.substitute;[exact mp|exact (and_left _ _ _ pm)|exact sub|exact (and_right _ _ _ (ArithmeticFusedZeroHead.children G P LamNode n A b mp nv))|exact (right_scope _ _ _ _ _ _ scope shape)|exact use].
Qed.
End ArithmeticFusedHigherUnitLeaf.
Print Assumptions ArithmeticFusedHigherUnitLeaf.captured.
