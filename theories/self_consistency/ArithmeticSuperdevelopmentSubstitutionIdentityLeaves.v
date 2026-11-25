(** The two atomic alternatives construct an edge of the actual target graph.
    Only the selected variable uses the supplied argument edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticNormalConstructors ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionIdentityAtoms.
Module ArithmeticSuperdevelopmentSubstitutionIdentityLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Definition transport G p n a b x y (A:derives G (Eq a x)) (B:derives G (Eq b y)) (O:derives G (target p n a b)):derives G (target p n x y).
Proof. eapply ArithmeticFactTransport.transport;[|exact O];split;[apply eq_reflexivity|split;[exact A|split;[exact B|exact tt]]]. Defined.
Definition at_inputs G p var i m n k x y a b (F:ArithmeticSuperdevelopmentSubstitutionActionModels.settings G p)
 (H:derives G (inputs p m (unary (ArithmeticNormalConstructors.leaf_tag var) i) (unary (ArithmeticNormalConstructors.leaf_tag var) i) n k x y a b)):derives G (target p n a b).
Proof.
 pose (t:=unary (ArithmeticNormalConstructors.leaf_tag var) i).
 pose proof (and_right _ _ _ (and_right _ _ _ H)) as c;pose proof (and_left _ _ _ c) as bound.
 pose proof (transitive G n (Add n t) (p 13) (ArithmeticAdditionCancellation.extend_right G n t) bound) as N.
 pose proof (and_right _ _ _ (and_right _ _ _ c)) as xs;pose proof (and_right _ _ _ (and_right _ _ _ xs)) as e.
 pose proof (and_right _ _ _ e) as rw;pose proof (and_left _ _ _ rw) as l;pose proof (and_right _ _ _ rw) as r.
 pose proof (ArithmeticDiscreteOrder.reflects G a (p 6) (field_bound G (p 7) (Succ (p 6)) Substitute [k;x;t;a] 3 l)) as B.
 pose proof (ArithmeticSuperdevelopmentSubstitutionActionModels.head_room G p n a a F (transitive _ _ _ _ N (ArithmeticSuperdevelopmentSubstitutionActionModels.seed_room F)) B B) as hh.
 pose proof (ArithmeticSuperdevelopment.refl G (p 10) (p 9) (Succ (p 8)) (p 11) n a (ArithmeticSuperdevelopmentSubstitutionActionModels.target_graph F) hh) as re.
 pose proof (ArithmeticSuperdevelopmentSubstitutionActionModels.inject_argument G p n x y F N (and_left _ _ _ xs) (and_left _ _ _ e)) as sel.
 eapply or_elim;[exact (ArithmeticSuperdevelopmentSubstitutionIdentityAtoms.leaves G var (p 6) (p 7) k x y i a b (ArithmeticSuperdevelopmentSubstitutionActionModels.raw_model G p F) l r)| |].
 - eapply transport;[apply eq_reflexivity|apply here|apply under;exact re].
 - eapply transport;[apply symmetry;eapply and_left;apply here|apply symmetry;eapply and_right;apply here|apply under;exact sel].
Defined.
Theorem row G p m var i (F:ArithmeticSuperdevelopmentSubstitutionActionModels.settings G p):
 derives G (ArithmeticSuperdevelopmentSubstitutionActionSyntax.row p m (unary (ArithmeticNormalConstructors.leaf_tag var) i) (unary (ArithmeticNormalConstructors.leaf_tag var) i)).
Proof. apply build;intros K f mv n k x y a b H;rewrite ArithmeticArgumentPruning.unary_rename in H.
 eapply at_inputs;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K f mv (ArithmeticSuperdevelopmentSubstitutionInduction.ren f p) (fun _=>eq_refl) F)|exact H]. Qed.
End ArithmeticSuperdevelopmentSubstitutionIdentityLeaves.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionIdentityLeaves.row.
