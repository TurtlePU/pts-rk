(** Upward construction of coded reduction profiles from their immediate successors. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
  ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution
  ArithmeticBoundedDigits ArithmeticTableAppend ArithmeticDigitTotality ArithmeticDivisionTotality ArithmeticExponentLaws
  ArithmeticAdditionOrder ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticBetaPrefix ArithmeticOriginalStepProgram
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions
  ArithmeticHornProofs ArithmeticSubstitutionFunctionality ArithmeticNormalStepExclusion
  ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryConstructors
  ArithmeticPartialWorkerProfile ArithmeticTerminalWorkerProfile ArithmeticLambdaWorkerProfile ArithmeticStandardBetaBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNumericEnvelopes ArithmeticStrongInduction ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments.
Module ArithmeticProfileConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticNormalStepExclusion.ArithmeticNormalStepExclusion
  ArithmeticOriginalStepProgram.ArithmeticOriginalStepProgram ArithmeticTerminalWorkerProfile.ArithmeticTerminalWorkerProfile.

Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticPartialWorkerProfile.ArithmeticPartialWorkerProfile
 ArithmeticLambdaWorkerProfile.ArithmeticLambdaWorkerProfile ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Definition children M Q n t h V:=BAll M (Imp
 (fact (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0))
 (profile (shift_term M) (shift_term Q) (shift_term n) (Var 0) (shift_term h) (shift_term V))).
Lemma children_rename M Q n t h V f : rename_formula f (children M Q n t h V)=
 children (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f h) (rename_term f V).
Proof. unfold children,BAll;cbn [rename_formula];rewrite fact_rename,profile_rename,!rename_shift;reflexivity. Qed.
Definition use_child G M Q n t h V u (HC:derives G (children M Q n t h V)) (HS:derives G (fact M Q n t u)) :
 derives G (profile M Q n u h V).
Proof.
 pose proof (all_elim _ _ u HC) as D;unfold inst in D;cbn [subst_formula subst_term replace_zero] in D;
 rewrite fact_subst,profile_subst,!instantiate_shift_term in D.
 eapply imp_elim;[eapply imp_elim;[exact D|]|exact HS].
 apply reflects;exact (ArithmeticCheckerFacts.field_bound G Q (Succ M) Context [n;t;u] 2 HS).
Defined.
Definition observe_child G M Q n t h V e l L a u
 (HC:derives G (children M Q n t h V)) (BE:derives G (Le e (storage M)))
 (BL:derives G (Le l (Succ (Succ h)))) (HE:derives G (Eq l (Succ a)))
 (HH:derives G (history M Q n t e l L)) (DU:derives G (digitF L (width M) a u))
 (HS:derives G (fact M Q n t u)) : derives G (And (Le l (Succ h)) (Le e V)).
Proof.
 assert (BAL:derives G (Le a l)).
 { eapply right_equality;[apply symmetry;exact HE|apply successor_right,reflexive]. }
 assert (BAH:derives G (Le a (Succ h))).
 { apply reflects;eapply left_equality;[exact HE|exact BL]. }
 pose proof (trim G M Q n L a u e (transitive _ _ _ _ BAL (length_bound _ _ _ _ _ _ _ _ HH))
   (initial _ _ _ _ _ _ _ _ HH) DU
   (ArithmeticNormalHistoryTraversal.shorten G M Q n L l a BAL (trace_rows _ _ _ _ _ _ _ _ HH))) as D.
 pose proof (observe_prefix G M Q n u h V e a (use_child G M Q n t h V u HC HS) BE BAH D) as bounds.
 apply and_intro;[eapply left_equality;[apply symmetry;exact HE|apply successor_monotone;eapply and_left;exact bounds]|
 eapply and_right;exact bounds].
Defined.
Definition positive_observation G M Q n t h V e l L a
 (HC:derives G (children M Q n t h V)) (BE:derives G (Le e (storage M)))
 (BL:derives G (Le l (Succ (Succ h)))) (HE:derives G (Eq l (Succ a)))
 (HH:derives G (history M Q n t e l L)) : derives G (And (Le l (Succ h)) (Le e V)).
Proof.
 pose proof (renaming _ _ S HC) as PC;rewrite children_rename in PC.
 pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE;rewrite storage_rename in PE.
 pose proof (renaming _ _ S BL) as PL.
 pose proof (renaming _ _ S HE) as PA.
 pose proof (renaming _ _ S HH) as PH;rewrite history_rename in PH.
 eapply ex_elim;[exact (ArithmeticNormalHistoryTraversal.previous G M Q n L l a t HE (last _ _ _ _ _ _ _ _ HH)
   (trace_rows _ _ _ _ _ _ _ _ HH))|].
 eapply observe_child;[apply under;exact PC|apply under;exact PE|apply under;exact PL|apply under;exact PA|
 apply under;exact PH|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition observation G M Q n t h V e l L (HC:derives G (children M Q n t h V))
 (BT:derives G (Le t V)) (BE:derives G (Le e (storage M)))
 (BL:derives G (Le l (Succ (Succ h)))) (HH:derives G (history M Q n t e l L)) :
 derives G (And (Le l (Succ h)) (Le e V)).
Proof.
 eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split G l)| |].
 - apply and_intro;[eapply left_equality;[apply symmetry,here|apply zero]|].
   eapply left_equality;[|apply under;exact BT].
   eapply (ArithmeticNormalHistoryTraversal.finish _ M L l t e);[apply here|
    apply under;exact (last _ _ _ _ _ _ _ _ HH)|apply under;exact (initial _ _ _ _ _ _ _ _ HH)].
 - pose proof (renaming _ _ S HC) as PC;rewrite children_rename in PC.
   pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE;rewrite storage_rename in PE.
   pose proof (renaming _ _ S BL) as PL.
   pose proof (renaming _ _ S HH) as PH;rewrite history_rename in PH.
   eapply ex_elim;[apply here|].
   eapply positive_observation;[do 2 apply under;exact PC|do 2 apply under;exact PE|
   do 2 apply under;exact PL|eapply and_right;apply here|do 2 apply under;exact PH].
Defined.
Theorem from_children G M Q n t h V (HC:derives G (children M Q n t h V))
 (BH:derives G (Le (Succ (Succ h)) M)) (BM:derives G (Le t M)) (BT:derives G (Le t V)) :
 derives G (profile M Q n t (Succ h) V).
Proof.
 apply and_intro;[exact BH|]. apply and_intro;[exact BM|].
 pose proof (push 3 (storage M) G _ HC) as PC;unfold raise in PC;rewrite children_rename in PC.
 pose proof (push 3 (storage M) G _ BT) as PT.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply observation;[do 2 apply under;exact PC|do 2 apply under;exact PT| |apply under,here|apply here].
 do 4 apply under. rewrite <- storage_rename.
 replace (rename_term (fun i=>3+i) (storage M)) with (shift_term (shift_term (shift_term (storage M))))
 by (unfold shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity). apply here.
Qed.
Theorem successor_equivalence G M Q n t h V : derives G (Iff (profile M Q n t (Succ h) V)
 (And (Le (Succ (Succ h)) M) (And (Le t M) (And (Le t V) (children M Q n t h V))))).
Proof.
 apply and_intro;apply imp_intro.
 - apply and_intro;[eapply and_left;apply here|].
   apply and_intro;[eapply and_left;eapply and_right;apply here|].
   apply and_intro;[eapply current;apply here|].
   pose proof (renaming _ _ S (here G (profile M Q n t (Succ h) V))) as PH;rewrite profile_rename in PH.
   apply all_intro,imp_intro,imp_intro;eapply after_step;[do 2 apply under;exact PH|apply here].
 - eapply from_children;[do 3 eapply and_right|eapply and_left|eapply and_left;eapply and_right|
   eapply and_left;do 2 eapply and_right];apply here.
Qed.

(** Inversion on the seven original reduction rules. The codomain is at the next binder depth. *)
Definition part (left:bool) (a b:term):=if left then a else b.
Definition level (left:bool) n:=if left then n else Succ n.
Definition changed (left:bool) c u:=if left then binary TPi u c else binary TPi c u.
Definition move (left:bool) M Q n a b y u :=
 And (fact M Q (level left n) (part left a b) u) (Eq (changed left (part left b a) u) y).
Definition moves (left:bool) M Q n a b y := BEx M (move left (shift_term M) (shift_term Q)
 (shift_term n) (shift_term a) (shift_term b) (shift_term y) (Var 0)).
Lemma move_rename s M Q n a b y u f : rename_formula f (move s M Q n a b y u)=
 move s (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f y) (rename_term f u).
Proof. destruct s;unfold move,part,changed,level;cbn [rename_formula rename_term];rewrite fact_rename,binary_rename;reflexivity. Qed.
Lemma move_subst s M Q n a b y u f : subst_formula f (move s M Q n a b y u)=
 move s (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f a) (subst_term f b) (subst_term f y) (subst_term f u).
Proof. destruct s;unfold move,part,changed,level;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma moves_rename s M Q n a b y f : rename_formula f (moves s M Q n a b y)=
 moves s (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f y).
Proof. unfold moves,BEx;cbn [rename_formula];rewrite move_rename,!rename_shift;reflexivity. Qed.
Definition single_move G s M Q n a b y u (HM:derives G (move s M Q n a b y u)) : derives G (moves s M Q n a b y).
Proof.
 apply (ex_intro _ _ u);unfold inst;cbn [subst_formula];rewrite move_subst,!instantiate_shift_term.
 apply and_intro;[|exact HM]. apply reflects;exact (ArithmeticCheckerFacts.field_bound G Q (Succ M)
  Context [level s n;part s a b;u] 2 (and_left _ _ _ HM)).
Defined.
Definition options M Q n a b y:=Or (moves true M Q n a b y) (moves false M Q n a b y).
Lemma options_rename M Q n a b y f : rename_formula f (options M Q n a b y)=
 options (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f y).
Proof. unfold options;cbn [rename_formula];rewrite !moves_rename;reflexivity. Qed.
Definition inversion_beta G M Q R m n a b y : branch beta_rule G M R m Q (Succ M)
 (query n (binary TPi a b) y) (options M Q n a b y).
Proof.
 unfold branch;rewrite beta_size;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C beta_rule R m Q (Succ M) Context
  [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;binary TPi a b;y] 1 eq_refl (here _ _)) as E end.
 rewrite beta_size in E;cbn [nth] in E;unfold up in E;rewrite binary_rename in E.
 eapply (ArithmeticTreeDeductions.unary_distinct _ TApp TPi);[discriminate|exact E].
Defined.
Definition inversion_context G q side M Q R m n a b y : branch (original_rule q side) G M R m Q (Succ M)
 (query n (binary TPi a b) y) (options M Q n a b y).
Proof.
 unfold branch;rewrite rule_size;unfold raise;rewrite options_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (original_rule q side) R m Q (Succ M) Context (node_arguments q side)
  [n;binary TPi a b;y] 0 (rule_head q side) (here _ _)) as EN;
 pose proof (argument C (original_rule q side) R m Q (Succ M) Context (node_arguments q side)
  [n;binary TPi a b;y] 1 (rule_head q side) (here _ _)) as ET;
 pose proof (argument C (original_rule q side) R m Q (Succ M) Context (node_arguments q side)
  [n;binary TPi a b;y] 2 (rule_head q side) (here _ _)) as EY;
 pose proof (recursive_premise C (original_rule q side) R m Q (Succ M) (query n (binary TPi a b) y) 0 Context
  [child_context q side;child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS end.
 rewrite rule_size in EN,ET,EY,HS;cbn [node_arguments nth] in EN,ET,EY;unfold up in ET;rewrite binary_rename in ET.
 destruct q.
 - destruct side.
   + apply or_left,(single_move _ _ _ _ _ _ _ _ (Var 3)),and_intro.
     * eapply ArithmeticFactTransport.transport;[|exact HS]. split;[exact EN|split;[eapply binary_first;exact ET|split;[apply eq_reflexivity|exact tt]]].
     * eapply ArithmeticEquality.transitivity;[|exact EY]. apply binary_equal;[apply eq_reflexivity|apply symmetry;eapply binary_second;exact ET].
   + apply or_right,(single_move _ _ _ _ _ _ _ _ (Var 3)),and_intro.
     * eapply ArithmeticFactTransport.transport;[|exact HS]. split;[apply successor;exact EN|split;[eapply binary_second;exact ET|split;[apply eq_reflexivity|exact tt]]].
     * eapply ArithmeticEquality.transitivity;[|exact EY]. apply binary_equal;[apply symmetry;eapply binary_first;exact ET|apply eq_reflexivity].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TPi);[discriminate|exact ET].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TApp TPi);[discriminate|exact ET].
Defined.
Theorem invert_product G M Q R m n a b y (HM:derives G (model M R m Q))
 (HS:derives G (fact M Q n (binary TPi a b) y)) : derives G (options M Q n a b y).
Proof.
 eapply cases;[|exact HM|exact HS].
 split;[apply inversion_beta|].
 split;[apply (inversion_context _ PiNode true)|].
 split;[apply (inversion_context _ PiNode false)|].
 split;[apply (inversion_context _ LamNode true)|].
 split;[apply (inversion_context _ LamNode false)|].
 split;[apply (inversion_context _ AppNode true)|].
 split;[apply (inversion_context _ AppNode false)|].
 exact tt.
Qed.

(** Iterating the successor construction. The counter bounds the sum of the
    two remaining heights. Both component endpoints stay within their own
    budgets, which bounds the encoded product by monotonicity. *)
Definition family (M Q n V W:term) (i:nat) := match i with 0=>M|1=>Q|2=>n|3=>V|_=>W end.
Definition component (f:nat->term) (s:bool) a b h k:=profile (f 0) (f 1) (level s (f 2))
 (part s a b) (part s h k) (part s (f 3) (f 4)).
Definition product (f:nat->term) a b k:=profile (f 0) (f 1) (f 2) (binary TPi a b) k (binary TPi (f 3) (f 4)).
Definition premise (f:nat->term) a b h k i:=And (Le (Add h k) i)
 (And (Le (Succ i) (f 0)) (And (Le (binary TPi a b) (f 0)) (And (component f true a b h k) (component f false a b h k)))).
Definition goal_at f a b h k i:=Imp (premise f a b h k i) (product f a b i).
Definition stage f i := ArithmeticBoundedQuantifierBlocks.alls 4 (f 0)
 (goal_at (fun j=>up 4 (f j)) (Var 3) (Var 2) (Var 1) (Var 0) (up 4 i)).
Definition property f:=stage (fun j=>shift_term (f j)) (Var 0).
Lemma premise_rename f a b h k i rho : rename_formula rho (premise f a b h k i)=
 premise (fun j=>rename_term rho (f j)) (rename_term rho a) (rename_term rho b) (rename_term rho h) (rename_term rho k) (rename_term rho i).
Proof. unfold premise,component;cbn [rename_formula rename_term part level];rewrite !profile_rename,binary_rename;reflexivity. Qed.
Lemma goal_at_rename f a b h k i rho : rename_formula rho (goal_at f a b h k i)=
 goal_at (fun j=>rename_term rho (f j)) (rename_term rho a) (rename_term rho b) (rename_term rho h) (rename_term rho k) (rename_term rho i).
Proof. unfold goal_at,product;cbn [rename_formula];rewrite premise_rename,profile_rename,!binary_rename;reflexivity. Qed.
Lemma goal_at_subst f a b h k i rho : subst_formula rho (goal_at f a b h k i)=
 goal_at (fun j=>subst_term rho (f j)) (subst_term rho a) (subst_term rho b) (subst_term rho h) (subst_term rho k) (subst_term rho i).
Proof. unfold goal_at,product,premise,component;cbn [subst_formula subst_term part level];rewrite !profile_subst;reflexivity. Qed.
Lemma stage_rename f i rho : rename_formula rho (stage f i)=stage (fun j=>rename_term rho (f j)) (rename_term rho i).
Proof. unfold stage;rewrite all_block_rename,goal_at_rename,up_rename;unfold goal_at,premise,product,component;rewrite !up_rename;reflexivity. Qed.
Lemma stage_subst f i rho : subst_formula rho (stage f i)=stage (fun j=>subst_term rho (f j)) (subst_term rho i).
Proof. unfold stage;rewrite ArithmeticUniversalBlocks.block_subst,goal_at_subst,lifted_up;unfold goal_at,premise,product,component;rewrite !lifted_up;reflexivity. Qed.
Lemma prop_inst f i : inst i (property f)=stage f i.
Proof. unfold property,inst;rewrite stage_subst;unfold stage,goal_at,premise,product,component;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma prop_next f : subst_formula next_subst (property f)=stage (fun j=>shift_term (f j)) (Succ (Var 0)).
Proof. unfold property;rewrite stage_subst;unfold stage,goal_at,premise,product,component;rewrite !next_shift;reflexivity. Qed.
Lemma prop_bounded f : bounded (property f).
Proof. apply alls_bounded,bounded_imp;[|apply profile_bounded].
 do 3 (apply bounded_and;[constructor|]);apply bounded_and;apply profile_bounded. Qed.
Definition src G M Q n t h V (H:derives G (profile M Q n t h V)):derives G (Le t M).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition height G M Q n t h V (H:derives G (profile M Q n t h V)):derives G (Le h M).
Proof. apply ArithmeticCallBounds.forget_successor;eapply and_left;exact H. Defined.
Definition active G (s:bool) f a b h k i (H:derives G (premise f a b h k i)):derives G (component f s a b h k).
Proof. destruct s;[eapply and_left|eapply and_right];do 3 eapply and_right;exact H. Defined.
Definition current_bound G f a b h k i (H:derives G (premise f a b h k i)):derives G (Le (binary TPi a b) (binary TPi (f 3) (f 4))).
Proof. apply ArithmeticStandardBetaBounds.binary_monotone;
 [exact (current _ _ _ _ _ _ _ (active G true f a b h k i H))|exact (current _ _ _ _ _ _ _ (active G false f a b h k i H))]. Defined.
Definition apply_stage G f a b h k i (D:derives G (stage f i)) (H:derives G (premise f a b h k i)) : derives G (product f a b i).
Proof.
 pose (args:=fun j=>match j with 0=>k|1=>h|2=>b|_=>a end).
 assert (HB:forall j,j<4->derives G (Le (args j) (f 0))).
 { intros [|[|[|[|j]]]] HJ;try lia;unfold args;
   [eapply height;exact (active G false f a b h k i H)|eapply height;exact (active G true f a b h k i H)|
    eapply src;exact (active G false f a b h k i H)|eapply src;exact (active G true f a b h k i H)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (f 0) _ args HB D) as E.
 rewrite goal_at_subst,ArithmeticLocalAssignments.assign_up in E;unfold goal_at,premise,product,component in E;rewrite !ArithmeticLocalAssignments.assign_up in E.
 exact (imp_elim _ _ _ E H).
Defined.
Definition profile_value G M Q n t h V W (H:derives G (profile M Q n t h V)) (B:derives G (Le V W)) :
 derives G (profile M Q n t h W).
Proof.
 apply and_intro;[eapply and_left;exact H|]. apply and_intro;[eapply src;exact H|].
 pose proof (push 3 (storage M) G _ H) as PH;unfold raise in PH;rewrite profile_rename in PH.
 pose proof (push 3 (storage M) G _ B) as PB.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives ?C _=>assert (D:derives C (And (Le (Var 1) (up 3 h)) (Le (Var 2) (up 3 V)))) end.
 { eapply observe;[do 2 apply under;exact PH| |apply under,here|apply here].
   do 4 apply under;unfold up;rewrite <- storage_rename;replace (rename_term (fun i=>3+i) (storage M)) with
    (shift_term (shift_term (shift_term (storage M)))) by (unfold shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity);apply here. }
 apply and_intro;[eapply and_left;exact D|eapply transitive;[eapply and_right;exact D|do 2 apply under;exact PB]].
Defined.
Definition zero_move G s f a b h k y u (H:derives G (premise f a b h k Zero))
 (D:derives G (move s (f 0) (f 1) (f 2) a b y u)) : derives G Bot.
Proof.
 pose proof (reduction_positive _ _ _ _ _ _ _ _ (active G s f a b h k Zero H) (and_left _ _ _ D)) as E.
 eapply imp_elim;[apply (successor_impossible _ Zero)|]. eapply transitive;[exact E|].
 eapply (transitive _ _ (Add h k) _);[destruct s;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|eapply and_left;exact H].
Defined.
Definition zero_moves G s f a b h k y (H:derives G (premise f a b h k Zero)) (D:derives G (moves s (f 0) (f 1) (f 2) a b y)) :
 derives G Bot.
Proof.
 pose proof (renaming _ _ S H) as PH;rewrite premise_rename in PH.
 eapply ex_elim;[exact D|];eapply zero_move;[apply under;exact PH|eapply and_right;apply here].
Defined.
Definition zero_term G f R m a b h k (HM:derives G (model (f 0) R m (f 1)))
 (H:derives G (premise f a b h k Zero)) : derives G (product f a b Zero).
Proof.
 eapply profile_value;[eapply terminal_profile|exact (current_bound G f a b h k Zero H)].
 - pose proof (renaming _ _ S H) as PH;rewrite premise_rename in PH.
   pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
   apply all_intro,imp_intro,imp_intro. unfold shift_term;rewrite binary_rename.
   eapply or_elim;[eapply invert_product;[do 2 apply under;exact PM|apply here]|
    eapply (zero_moves _ true);[do 3 apply under;exact PH|apply here]|
    eapply (zero_moves _ false);[do 3 apply under;exact PH|apply here]].
 - eapply and_left;eapply and_right;exact H.
 - eapply and_left;do 2 eapply and_right;exact H.
Defined.

Definition replace_left (s:bool) (x u:term):=if s then u else x.
Definition replace_right (s:bool) (x u:term):=if s then x else u.
Definition lower_sum G s h k p i (E:derives G (Eq (part s h k) (Succ p)))
 (HI:derives G (Le (Add h k) (Succ i))) :
 derives G (Le (Add (replace_left s h p) (replace_right s k p)) i).
Proof.
 apply reflects;eapply left_equality;[|exact HI];destruct s;cbn [part] in E;cbn [replace_left replace_right].
 - eapply ArithmeticEquality.transitivity;[apply addition_left;exact E|apply left_successor].
 - eapply ArithmeticEquality.transitivity;[apply addition_right;exact E|apply arithmetic,addition_successor].
Defined.
Definition replace_height G M Q n t h k V (E:derives G (Eq h k)) (H:derives G (profile M Q n t h V)) :
 derives G (profile M Q n t k V).
Proof.
 pose proof (eq_subst G h k (profile (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0) (shift_term V))) as D.
 unfold inst in D;rewrite !profile_subst,!instantiate_shift_term in D;exact (D E H).
Defined.
Definition replace_source G M Q n t v h V (E:derives G (Eq t v)) (H:derives G (profile M Q n t h V)) :
 derives G (profile M Q n v h V).
Proof.
 pose proof (eq_subst G t v (profile (shift_term M) (shift_term Q) (shift_term n) (Var 0) (shift_term h) (shift_term V))) as D.
 unfold inst in D;rewrite !profile_subst,!instantiate_shift_term in D;exact (D E H).
Defined.
Definition descend G s f a b h k i y u p (D:derives G (stage f i)) (H:derives G (premise f a b h k (Succ i)))
 (BY:derives G (Le y (f 0))) (MU:derives G (move s (f 0) (f 1) (f 2) a b y u))
 (E:derives G (Eq (part s h k) (Succ p))) : derives G (profile (f 0) (f 1) (f 2) y i (binary TPi (f 3) (f 4))).
Proof.
 assert (EY:derives G (Eq (binary TPi (replace_left s a u) (replace_right s b u)) y)).
 { destruct s;eapply and_right;exact MU. }
 eapply replace_source;[exact EY|].
 eapply (apply_stage G f (replace_left s a u) (replace_right s b u) (replace_left s h p) (replace_right s k p) i D).
 apply and_intro;[eapply lower_sum;[exact E|eapply and_left;exact H]|].
 apply and_intro;[apply ArithmeticCallBounds.forget_successor;eapply and_left;eapply and_right;exact H|].
 apply and_intro;[eapply left_equality;[apply symmetry;exact EY|exact BY]|].
 pose proof (after_step _ _ _ _ _ _ _ _
  (replace_height _ _ _ _ _ _ _ _ E (active G s f a b h k (Succ i) H)) (and_left _ _ _ MU)) as PH.
 destruct s;apply and_intro;[exact PH|exact (active G false f a b h k (Succ i) H)|exact (active G true f a b h k (Succ i) H)|exact PH].
Defined.
Definition positive_move G s f a b h k i y u (D:derives G (stage f i))
 (H:derives G (premise f a b h k (Succ i))) (BY:derives G (Le y (f 0)))
 (MU:derives G (move s (f 0) (f 1) (f 2) a b y u)) : derives G (profile (f 0) (f 1) (f 2) y i (binary TPi (f 3) (f 4))).
Proof.
 pose proof (reduction_positive _ _ _ _ _ _ _ _ (active G s f a b h k (Succ i) H) (and_left _ _ _ MU)) as E.
 eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split G (part s h k))| |].
 - apply false_elim;eapply imp_elim;[apply (successor_impossible _ Zero)|eapply right_equality;[apply here|apply under;exact E]].
 - pose proof (renaming _ _ S D) as PD;rewrite stage_rename in PD.
   pose proof (renaming _ _ S H) as PH;rewrite premise_rename in PH.
   pose proof (renaming _ _ S BY) as PB.
   pose proof (renaming _ _ S MU) as PM;rewrite move_rename in PM.
   eapply ex_elim;[apply here|];unfold shift_formula;rewrite profile_rename,binary_rename.
   eapply (descend _ s (fun j=>shift_term (f j)) (shift_term a) (shift_term b) (shift_term h) (shift_term k)
     (shift_term i) (shift_term y) (shift_term u) (Var 0));[do 2 apply under;exact PD|do 2 apply under;exact PH|
     do 2 apply under;exact PB|do 2 apply under;exact PM|destruct s;eapply and_right;apply here].
Defined.
Definition positive_moves G s f a b h k i y (D:derives G (stage f i)) (H:derives G (premise f a b h k (Succ i)))
 (BY:derives G (Le y (f 0))) (MU:derives G (moves s (f 0) (f 1) (f 2) a b y)) :
 derives G (profile (f 0) (f 1) (f 2) y i (binary TPi (f 3) (f 4))).
Proof.
 pose proof (renaming _ _ S D) as PD;rewrite stage_rename in PD.
 pose proof (renaming _ _ S H) as PH;rewrite premise_rename in PH.
 pose proof (renaming _ _ S BY) as PB.
 eapply ex_elim;[exact MU|];unfold shift_formula;rewrite profile_rename,binary_rename.
 eapply (positive_move _ s (fun j=>shift_term (f j)));[apply under;exact PD|apply under;exact PH|apply under;exact PB|eapply and_right;apply here].
Defined.
Definition successor_term G f R m a b h k i (HM:derives G (model (f 0) R m (f 1))) (D:derives G (stage f i))
 (H:derives G (premise f a b h k (Succ i))) : derives G (product f a b (Succ i)).
Proof.
 eapply from_children;[|eapply and_left;eapply and_right;exact H|eapply and_left;do 2 eapply and_right;exact H|
 exact (current_bound G f a b h k (Succ i) H)].
 pose proof (renaming _ _ S D) as PD;rewrite stage_rename in PD.
 pose proof (renaming _ _ S H) as PH;rewrite premise_rename in PH.
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro,imp_intro;unfold shift_term;rewrite !binary_rename.
 eapply or_elim;[eapply invert_product;[do 2 apply under;exact PM|apply here]|
  eapply (positive_moves _ true (fun j=>shift_term (f j)));[do 3 apply under;exact PD|do 3 apply under;exact PH|do 2 apply under;apply here|apply here]|
  eapply (positive_moves _ false (fun j=>shift_term (f j)));[do 3 apply under;exact PD|do 3 apply under;exact PH|do 2 apply under;apply here|apply here]].
Defined.
Definition all_stages G f R m (HM:derives G (model (f 0) R m (f 1))) : derives G (All (property f)).
Proof.
 apply induct;[apply prop_bounded|rewrite prop_inst|].
 - pose proof (push 4 (f 0) G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   eapply (zero_term _ (fun j=>up 4 (f j)));[apply under;exact PM|apply here].
 - pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
   apply all_intro,imp_intro;rewrite prop_next.
   match goal with |-derives ?Z _=>
     pose proof (push 4 (shift_term (f 0)) Z _ (here _ (stage (fun j=>shift_term (f j)) (Var 0)))) as PD;
     pose proof (push 4 (shift_term (f 0)) Z _ (under _ _ _ PM)) as PQ end.
   unfold raise in PD,PQ;rewrite stage_rename in PD;rewrite model_rename in PQ.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   eapply (successor_term _ (fun j=>up 4 (shift_term (f j))));[apply under;exact PQ|apply under;exact PD|apply here].
Defined.

Theorem product_profile G M Q R m n a b h k V W (HM:derives G (model M R m Q))
 (HA:derives G (profile M Q n a h V)) (HB:derives G (profile M Q (Succ n) b k W))
 (BH:derives G (Le (Succ (Add h k)) M)) (BT:derives G (Le (binary TPi a b) M)) :
 derives G (profile M Q n (binary TPi a b) (Add h k) (binary TPi V W)).
Proof.
 pose (f:=family M Q n V W).
 pose proof (all_elim _ _ (Add h k) (all_stages G f R m HM)) as D;rewrite prop_inst in D.
 eapply (apply_stage G f a b h k (Add h k) D);apply and_intro;[apply reflexive|apply and_intro;[exact BH|]].
 apply and_intro;[exact BT|apply and_intro;[exact HA|exact HB]].
Qed.

Definition children_sentence:=ArithmeticQuantifierBlocks.alls 6
 (let M:=Var 5 in let Q:=Var 4 in let n:=Var 3 in let t:=Var 2 in let h:=Var 1 in let V:=Var 0 in
 Iff (profile M Q n t (Succ h) V)
  (And (Le (Succ (Succ h)) M) (And (Le t M) (And (Le t V) (children M Q n t h V))))).
Theorem universal_children : derives [] children_sentence.
Proof. do 6 apply all_intro;apply successor_equivalence. Qed.
Definition product_sentence:=ArithmeticQuantifierBlocks.alls 11
 (let M:=Var 10 in let Q:=Var 9 in let R:=Var 8 in let m:=Var 7 in let n:=Var 6 in let a:=Var 5 in
  let b:=Var 4 in let h:=Var 3 in let k:=Var 2 in let V:=Var 1 in let W:=Var 0 in
 Imp (model M R m Q) (Imp (profile M Q n a h V) (Imp (profile M Q (Succ n) b k W)
 (Imp (Le (Succ (Add h k)) M) (Imp (Le (binary TPi a b) M)
  (profile M Q n (binary TPi a b) (Add h k) (binary TPi V W))))))).
Theorem universal_product : derives [] product_sentence.
Proof. do 11 apply all_intro;do 5 apply imp_intro;eapply product_profile;
 [do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
End ArithmeticProfileConstruction.
Print Assumptions ArithmeticProfileConstruction.from_children.
Print Assumptions ArithmeticProfileConstruction.invert_product.
Print Assumptions ArithmeticProfileConstruction.product_profile.
Print Assumptions ArithmeticProfileConstruction.universal_children.
Print Assumptions ArithmeticProfileConstruction.universal_product.
