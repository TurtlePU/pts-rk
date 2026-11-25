(** A single explicitly bounded EA witness at the true grade of an
    original normal input. Every binder in that witness checks its body.
    The stronger continuation also retains all tracked free-variable grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticRankedRedexProgram ArithmeticSelectedStampProgram ArithmeticFiniteSetActions ArithmeticCallBounds ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticGuardedStampProgram ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness
 ArithmeticSelectedStampSupply ArithmeticSelectedStampSynthesis ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticGuardedStampInitialization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampStorage.ArithmeticSelectedStampStorage ArithmeticSelectedStampSupply.ArithmeticSelectedStampSupply.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticRankStampWitness.payload.
Definition matrix P Z V H n t g l h:=And (tables P Z V H) (And (raw P Z n t g l h) (guard P H n t l)).
Definition decorated P n t g:=exists_block 5 (storage P) (matrix (up_parameters 5 P) (Var 4) (Var 3) (Var 2) (up 5 n) (up 5 t) (up 5 g) (Var 1) (Var 0)).
Lemma tables_sub P Z V H f:subst_formula f (tables P Z V H)=tables (subst_parameters f P) (subst_term f Z) (subst_term f V) (subst_term f H).
Proof. unfold tables,graphs,ArithmeticRankStampWitness.graph;cbn [subst_formula];rewrite ArithmeticRankedRedexProgram.model_subst,ArithmeticSelectedStampProgram.model_subst,ArithmeticGuardedStampProgram.model_subst;reflexivity. Qed.
Lemma matrix_sub P Z V H n t g l h f:subst_formula f (matrix P Z V H n t g l h)=matrix (subst_parameters f P) (subst_term f Z) (subst_term f V)
 (subst_term f H) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f l) (subst_term f h).
Proof. unfold matrix,guard;cbn [subst_formula];rewrite tables_sub,ArithmeticRankStampWitness.payload_sub,ArithmeticGuardedStampProgram.guarded_subst;reflexivity. Qed.
Lemma matrix_ren P Z V H n t g l h f:rename_formula f (matrix P Z V H n t g l h)=matrix (rename_parameters f P) (rn f Z) (rn f V)
 (rn f H) (rn f n) (rn f t) (rn f g) (rn f l) (rn f h).
Proof. unfold matrix,guard;cbn [rename_formula];rewrite tables_ren,ArithmeticRankStampWitness.payload_ren,ArithmeticGuardedStampProgram.guarded_rename;reflexivity. Qed.
Lemma decorated_ren P n t g f:rename_formula f (decorated P n t g)=decorated (rename_parameters f P) (rn f n) (rn f t) (rn f g).
Proof. unfold decorated;rewrite block_rename,matrix_ren,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition accept G P Z V H n t g l h (T:derives G (tables P Z V H)) (B:derives G (raw P Z n t g l h)) (E:derives G (guard P H n t l)):
 derives G (decorated P n t g).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ B)) as ee.
 assert (cost:derives G (Le (ArithmeticRankStampWitness.carrier P) (storage P))).
 { eapply transitive;[apply small,reflexive|];eapply transitive;[apply successor_right,reflexive|eapply transitive;[apply ArithmeticDigitBounds.product_lower,successor_right,reflexive|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]]. }
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i:nat=>match i with 0=>h|1=>l|2=>H|3=>V|_=>Z end)).
 - intros [|[|[|[|[|i]]]]] I;try lia;first [eapply transitive;[exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 ee)|exact cost]|
 eapply transitive;[exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 ee)|exact cost]|
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ T)))|exact (and_left _ _ _ (and_right _ _ _ T))|exact (and_left _ _ _ T)].
 - rewrite matrix_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;apply and_intro;[exact T|apply and_intro;assumption].
Defined.
Theorem construct G P n D t T c v (M:derives G (conditions P)) (N:derives G (normal P n t))
 (TY:derives G (typing P n D t T)) (S0:derives G (sorted P n D T c v)):derives G (decorated P n t v).
Proof.
 eapply (supply G P);[exact M|];intros J f S1 F Z V H m;cbv zeta;intros rd sf sp tb;rewrite decorated_ren.
 pose (Y:=rename_parameters f P);pose (X:=ArithmeticSelectedStampWitness.Settings Y F Z V H).
 pose proof (m _ N) as nn;rewrite normal_rename in nn;pose proof (m _ TY) as ty;rewrite typing_rename in ty;pose proof (m _ S0) as ss;rewrite sorted_rename in ss.
 pose proof (ArithmeticSelectedStampSynthesis.synthesize J X S1 (rn f n) (rn f D) (rn f t) (rn f T) (rn f c) (rn f v) rd sf nn ty ss) as o.
 eapply ArithmeticSelectedStampWitness.open_output;[exact o|];intros K q w l h p;rewrite decorated_ren.
 pose proof (w _ tb) as tb0;rewrite tables_ren in tb0;eapply accept;[exact tb0|exact (and_left _ _ _ p)|exact (and_left _ _ _ (and_right _ _ _ p))].
Qed.
End ArithmeticGuardedStampInitialization.
Print Assumptions ArithmeticGuardedStampInitialization.construct.
