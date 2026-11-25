(** Only the first field of the three ranked worker queries changes.
    The encoded tail is preserved whole, including every computed output. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
Module ArithmeticWorkerGradeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition code op:=numeral (opcode_number (slot op)).
Definition label c r y:=pair_term c (pair_term r y).
Definition shifted d c r y:=label c (Add d r) y.
Definition ceiling W d:=shifted d W W W.
Definition test c:=Or (Eq c (code Replace)) (Or (Eq c (code Apply)) (Eq c (code SubstituteForm))).
Definition hit U T x:=And (Le (Succ x) (Succ U)) (member T x).
Definition point U T d x c r y:=Imp (Eq x (label c r y)) (Imp (test c) (hit U T (shifted d c r y))).
Definition at_code W U T d x:=alls 3 W (point (up 3 U) (up 3 T) (up 3 d) (up 3 x) (Var 2) (Var 1) (Var 0)).
Definition property W U T d:=at_code (shift_term W) (shift_term U) (shift_term T) (shift_term d) (Var 0).
Definition candidate W S U T d Q:=ArithmeticFiniteSets.realizes (ArithmeticRememberedInvariant.remember S (property W U T d)) Q (Succ W).
Lemma label_rename c r y f:rename_term f (label c r y)=label (rename_term f c) (rename_term f r) (rename_term f y).
Proof. unfold label;rewrite !pair_rename;reflexivity. Qed.
Lemma label_subst c r y f:subst_term f (label c r y)=label (subst_term f c) (subst_term f r) (subst_term f y).
Proof. unfold label;rewrite !pair_subst;reflexivity. Qed.
Lemma ceiling_rename W d f:rename_term f (ceiling W d)=ceiling (rename_term f W) (rename_term f d).
Proof. unfold ceiling,shifted;rewrite label_rename;reflexivity. Qed.
Lemma hit_rename U T x f:rename_formula f (hit U T x)=hit (rename_term f U) (rename_term f T) (rename_term f x).
Proof. unfold hit;cbn [rename_formula];rewrite member_rename;reflexivity. Qed.
Lemma point_bounded U T d x c r y:bounded (point U T d x c r y).
Proof. unfold point,test,hit;repeat first [apply ArithmeticBoundedDigits.digit_bounded|constructor]. Qed.
Lemma point_rename U T d x c r y f:rename_formula f (point U T d x c r y)=point (rename_term f U) (rename_term f T) (rename_term f d) (rename_term f x) (rename_term f c) (rename_term f r) (rename_term f y).
Proof. unfold point,test,shifted,code;cbn [rename_formula];rewrite hit_rename,!label_rename,!numeral_rename;reflexivity. Qed.
Lemma point_subst U T d x c r y f:subst_formula f (point U T d x c r y)=point (subst_term f U) (subst_term f T) (subst_term f d) (subst_term f x) (subst_term f c) (subst_term f r) (subst_term f y).
Proof. unfold point,test,shifted,code,hit;cbn [subst_formula subst_term];rewrite member_subst,!label_subst,!numeral_subst;reflexivity. Qed.
Lemma at_bounded W U T d x:bounded (at_code W U T d x). Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W U T d x f:rename_formula f (at_code W U T d x)=at_code (rename_term f W) (rename_term f U) (rename_term f T) (rename_term f d) (rename_term f x).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst W U T d x f:subst_formula f (at_code W U T d x)=at_code (subst_term f W) (subst_term f U) (subst_term f T) (subst_term f d) (subst_term f x).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst W U T d x:inst x (property W U T d)=at_code W U T d x.
Proof. unfold inst,property;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W U T d f:rename_formula (lift_rename f) (property W U T d)=property (rename_term f W) (rename_term f U) (rename_term f T) (rename_term f d).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma candidate_rename W S U T d Q f:rename_formula f (candidate W S U T d Q)=candidate (rename_term f W) (rename_term f S) (rename_term f U) (rename_term f T) (rename_term f d) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,ArithmeticRememberedInvariant.remember_rename,property_rename;reflexivity. Qed.
Definition coord G c r y W (H:derives G (Le (label c r y) W)):
 (derives G (Le c W)*derives G (Le r W)*derives G (Le y W))%type.
Proof.
 assert (D:derives G (Le (pair_term r y) W)) by (eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact H]).
 split;[split|].
 - eapply transitive;[|exact H];apply forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply transitive;[|exact D];apply forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply transitive;[|exact D];apply forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition fits G W d c r y (H:derives G (Le (label c r y) W)):derives G (Le (shifted d c r y) (ceiling W d)).
Proof. destruct (coord _ _ _ _ _ H) as [[C R] Y];apply ArithmeticStructuralCallBounds.pair_monotone;[exact C|apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticAdditionOrder.right_monotone;exact R|exact Y]]. Defined.
Definition hit_equal G U T x y (E:derives G (Eq x y)) (H:derives G (hit U T x)):derives G (hit U T y).
Proof. apply and_intro;[eapply left_equality;[apply successor;exact E|eapply and_left;exact H]|eapply ArithmeticCallCongruence.member_equal;[exact E|eapply and_right;exact H]]. Defined.
Definition shifted_equal G d c r y c' r' y' (E:derives G (Eq (label c r y) (label c' r' y'))):derives G (Eq (shifted d c r y) (shifted d c' r' y')).
Proof. pose proof (ArithmeticPairDeductions.second _ _ _ _ _ E) as V;apply ArithmeticCallCongruence.pair_equal;[eapply ArithmeticPairDeductions.first;exact E|apply ArithmeticCallCongruence.pair_equal;[apply addition;[apply eq_reflexivity|eapply ArithmeticPairDeductions.first;exact V]|eapply ArithmeticPairDeductions.second;exact V]]. Defined.
Definition introduce G W U T d c r y (H:derives G (hit U T (shifted d c r y))):derives G (at_code W U T d (label c r y)).
Proof.
 pose proof (push 3 W G _ H) as P;unfold raise in P;rewrite hit_rename in P;unfold shifted in P;rewrite label_rename in P.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply hit_equal;[eapply shifted_equal|do 2 apply under;exact P].
 unfold up;rewrite <-label_rename;apply under,here.
Defined.
Definition at_equal G W U T d x y (E:derives G (Eq x y)) (H:derives G (at_code W U T d x)):derives G (at_code W U T d y).
Proof. pose proof (eq_subst G x y (property W U T d)) as J;rewrite !property_inst in J;exact (J E H). Defined.
Definition use G W U T d c r y (P:derives G (at_code W U T d (label c r y))) (H:derives G (Le (label c r y) W)) (K:derives G (test c)):derives G (hit U T (shifted d c r y)).
Proof.
 destruct (coord _ _ _ _ _ H) as [[C R] Y];pose (a:=fun i:nat=>match i with 0=>y|1=>r|_=>c end).
 assert (B:forall i,i<3->derives G (Le (a i) W)) by (intros [|[|i]] L;assumption).
 pose proof (assigned 3 G W _ a B P) as D;rewrite point_subst,!assign_up in D;exact (imp_elim _ _ _ (imp_elim _ _ _ D (eq_reflexivity _ _)) K).
Defined.
End ArithmeticWorkerGradeSyntax.
Print Assumptions ArithmeticWorkerGradeSyntax.fits.
Print Assumptions ArithmeticWorkerGradeSyntax.use.
