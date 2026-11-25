(** Project the selected function and the actual argument substitution from
    a literal returned body whose operator is the zero de Bruijn variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNaturalFunctionality ArithmeticRankedSubstitutionVariable ArithmeticSubstitutionVariableGuards
 ArithmeticSuperdevelopmentSubstitutionBeta ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticApplicationResidualCases ArithmeticGreedyReturningApplication.
Module ArithmeticFusedHigherSelectedBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Definition at_zero G W R n i (m:derives G (model W R n))(h:derives G (fact R n Natural [Zero;i])):derives G (Eq i Zero).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G W R n Zero i m h)|eapply and_right;apply here|].
 apply false_elim;eapply ArithmeticNaturalFunctionality.positive_zero;[apply under;exact m|apply here].
Defined.
Definition hit G W R a x (m:derives G (model W R (Succ W)))(r:derives G (fact R (Succ W) Substitute [Zero;a;var Zero;x])):derives G (Eq x a).
Proof.
 eapply ArithmeticRankedSubstitutionVariable.observe;[exact m|exact r| |intros J f move _ eq;apply symmetry;exact eq].
 intros J f higher i name move number test _;pose proof (move _ m) as mm;rewrite model_rename in mm.
 pose (eq:=at_zero J _ _ _ i mm number);apply false_elim;destruct higher.
 - eapply ArithmeticSubstitutionVariableGuards.strict_equal;[exact test|apply symmetry;exact eq].
 - eapply ArithmeticSubstitutionVariableGuards.strict_equal;[exact test|exact eq].
Defined.
Definition project G p a t x X (pm:derives G (frame p))(r:derives G (sub p (app (var Zero) t) a x))
 (use:forall J f y,mv G J f->derives J (Eq (rn f x)(app (rn f a) y))->derives J (sub (ren f p)(rn f t)(rn f a)y)->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node G ArithmeticBinaryConstructors.AppNode (p 2)(p 1) Zero a (var Zero)t x);
 [exact (and_left _ _ _ pm)|exact r|].
 intros J f move left right formal point.
 pose proof (move _ pm) as mm;rewrite frame_rename in mm.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ point))) as leftrow;rewrite ArithmeticArgumentPruning.unary_rename in leftrow.
 pose (eq:=hit J _ _ _ left (and_left _ _ _ mm) leftrow).
 eapply (use J f right move);[eapply transitivity;[exact (and_left _ _ _ point)|apply ArithmeticBinaryConstructors.binary_equal;[exact eq|apply eq_reflexivity]]|].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point)))];split;[apply eq_reflexivity|split;[apply symmetry;exact (and_left _ _ _ (and_right _ _ _ point))|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition literal G p f a x outer tail (head:derives G (Eq f (lam outer (app (var Zero)tail))))(r:derives G (ArithmeticParallelPassViewSyntax.beta p f a x)):
 derives G (sub p (app (var Zero)tail) a x).
Proof.
 eapply ArithmeticGreedyReturningApplication.open_beta;[exact r|];intros J g A b move hd raw;rewrite ArithmeticParallelPassViewSyntax.contracted_rename.
 pose proof (move _ head) as shape;cbn [rename_formula] in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose (eq:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ hd)shape)).
 eapply ArithmeticFactTransport.transport;[|exact raw];repeat first [split|apply eq_reflexivity|exact eq|exact tt].
Defined.
Definition captured G p q s n grade z F V k x f a outer tail X (pm:derives G (frame p))(cap:derives G (ArithmeticApplicationResidualCases.capture p q s n grade z F V k x f a))
 (head:derives G (Eq f (lam outer (app (var Zero)tail))))
 (use:forall J g y,mv G J g->derives J (Eq (rn g x)(app (rn g a) y))->derives J (sub (ren g p)(rn g tail)(rn g a)y)->derives J (rename_formula g X)):
 derives G X.
Proof. eapply project;[exact pm|eapply literal;[exact head|exact (and_left _ _ _ (and_right _ _ _ cap))]|exact use]. Defined.
End ArithmeticFusedHigherSelectedBody.
Print Assumptions ArithmeticFusedHigherSelectedBody.captured.
