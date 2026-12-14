(** A product's original sort bounds the numerical grades of both sorted
    children. Recover all codes and the exact Maximum in an independent
    model selected solely from that fixed numerical bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticNaturalModelRecovery ArithmeticNumericEnvelopes ArithmeticMaximumFunctionality ArithmeticTypedSourceProductGrade
 ArithmeticFusedSpineVariableResult ArithmeticFactTransport ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticModelCarrier ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedSortRule ArithmeticTypedSourceProductTyping ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineProductGrades.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Definition capacity r:=Add (ArithmeticNumericEnvelopes.head_limit r) (invoke Maximum [r;r;r]).
Lemma capacity_ren r f:rename_term f (capacity r)=capacity (rename_term f r).
Proof. unfold capacity;cbn [rename_term];rewrite ArithmeticNumericEnvelopes.head_limit_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition max_transfer G B R H T x y z r (MR:derives G (model B R (Succ B))) (MT:derives G (model H T (Succ H)))
 (C:derives G (Le (invoke Maximum [r;r;r]) H)) (Z:derives G (Le z r)) (MX:derives G (fact R (Succ B) Maximum [x;y;z])):
 derives G (fact T (Succ H) Maximum [x;y;z]).
Proof.
 pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ MR MX) as OUT.
 pose proof (and_left _ _ _ OUT) as XZ;pose proof (and_left _ _ _ (and_right _ _ _ OUT)) as YZ.
 pose proof (transitive _ _ _ _ XZ Z) as X;pose proof (transitive _ _ _ _ YZ Z) as Y.
 assert (bound:forall v,derives G (Le v r)->derives G (Le (invoke Maximum [x;y;v]) H)).
 { intros v V;eapply transitive;[|exact C];unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 eapply or_elim;[exact (and_right _ _ _ (and_right _ _ _ OUT))| |].
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticTypedSourceProductGrade.maximum _ false H T x y);[apply under;exact MT|
 eapply right_equality;[apply here|apply under;exact YZ]|apply under;apply bound,X]].
   do 2 (split;[apply eq_reflexivity|]);split;[apply symmetry,here|exact tt].
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticTypedSourceProductGrade.maximum _ true H T x y);[apply under;exact MT|
 eapply right_equality;[apply here|apply under;exact XZ]|apply under;apply bound,Y]].
   do 2 (split;[apply eq_reflexivity|]);split;[apply symmetry,here|exact tt].
Defined.
Definition numbers B R a av b bv c cv:=And (fact R (Succ B) Natural [a;av]) (And (fact R (Succ B) Natural [b;bv])
 (And (fact R (Succ B) Natural [c;cv]) (fact R (Succ B) Maximum [Succ av;bv;cv]))).
Lemma numbers_ren B R a av b bv c cv f:rename_formula f (numbers B R a av b bv c cv)=numbers (rename_term f B) (rename_term f R) (rename_term f a) (rename_term f av)
 (rename_term f b) (rename_term f bv) (rename_term f c) (rename_term f cv).
Proof. unfold numbers;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition limited r a av b bv c cv:=And (Le (Succ av) cv) (And (Le bv cv) (And (Le a (capacity r)) (And (Le b (capacity r)) (Le c (capacity r))))).
Lemma limited_ren r a av b bv c cv f:rename_formula f (limited r a av b bv c cv)=limited (rename_term f r) (rename_term f a) (rename_term f av)
 (rename_term f b) (rename_term f bv) (rename_term f c) (rename_term f cv).
Proof. unfold limited;cbn [rename_formula rename_term];rewrite capacity_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition small G S R T r a av b bv c cv (MS:derives G (model S R (Succ S))) (MT:derives G (model (capacity r) T (Succ (capacity r))))
 (N:derives G (numbers S R a av b bv c cv)) (C:derives G (Le cv r)):
 derives G (And (numbers (capacity r) T a av b bv c cv) (limited r a av b bv c cv)).
Proof.
 assert (H:derives G (fact R (Succ S) Maximum [Succ av;bv;cv])) by (get N).
 pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ MS H) as X.
 assert (B:forall v k,derives G (fact R (Succ S) Natural [k;v])->derives G (Le v r)->derives G (fact T (Succ (capacity r)) Natural [k;v])).
 { intros v k nv HV;eapply ArithmeticNaturalModelRecovery.recover;[exact MS|exact MT|eapply transitive;[apply ArithmeticNumericEnvelopes.head_monotone;exact HV|apply ArithmeticAdditionCancellation.extend_right]|exact nv]. }
 assert (NA:derives G (fact T (Succ (capacity r)) Natural [a;av])) by (apply B;[get N|eapply transitive;[apply ArithmeticCallBounds.forget_successor;get X|exact C]]).
 assert (NB:derives G (fact T (Succ (capacity r)) Natural [b;bv])) by (apply B;[get N|eapply transitive;[get X|exact C]]).
 assert (NC:derives G (fact T (Succ (capacity r)) Natural [c;cv])) by (apply B;[get N|exact C]).
 apply and_intro.
 - apply and_intro;[exact NA|apply and_intro;[exact NB|apply and_intro;[exact NC|]]].
   eapply max_transfer;[exact MS|exact MT|apply ArithmeticDigitBounds.extend_left|exact C|exact H].
 - unfold limited;apply and_intro;[get X|apply and_intro;[get X|]];apply and_intro;[|apply and_intro];apply ArithmeticDiscreteOrder.reflects;
 [exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [a;av] 0 NA)|exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [b;bv] 0 NB)|exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [c;cv] 0 NC)].
Defined.
Definition recover G S K r a av b bv c cv (MS:derives G (conditions S)) (MK:derives G (conditions K)) (C:derives G (Le cv r))
 (ROOM:derives G (Le (capacity r) (syntax_bound K))) (N:derives G (numbers (syntax_bound S) (syntax_table S) a av b bv c cv)):
 derives G (And (numbers (syntax_bound K) (syntax_table K) a av b bv c cv) (limited r a av b bv c cv)).
Proof.
 apply (ArithmeticFusedSpineVariableResult.original G (capacity r));intros L g mv T MT. rewrite capacity_ren in MT.
 cbn [rename_formula];rewrite numbers_ren,limited_ren.
 pose proof (mv _ N) as PN;rewrite numbers_ren in PN;pose proof (mv _ MS) as PS;rewrite conditions_rename in PS;pose proof (mv _ MK) as PK;rewrite conditions_rename in PK.
 pose proof (mv _ ROOM) as PR;cbn [rename_formula] in PR;rewrite capacity_ren in PR.
 pose proof (small _ _ _ T (rename_term g r) _ _ _ _ _ _ (original_model _ _ PS) MT PN (mv _ C)) as V.
 apply and_intro;[|exact (and_right _ _ _ V)]. pose proof (and_left _ _ _ V) as W.
 unfold numbers;do 3 (apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[exact PR|exact MT|exact (original_model _ _ PK)|get W]|]).
 eapply ArithmeticModelCarrier.original_fact;[exact PR|exact MT|exact (original_model _ _ PK)|get W].
Defined.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation pi:=(binary StructuralCodes.TPi).
Local Abbreviation sort:=ArithmeticTypedSourcePackets.sort.
Local Abbreviation natf:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation parts:=ArithmeticTypedSourceProductTyping.components.
Lemma capacity_sub r g:subst_term g (capacity r)=capacity (subst_term g r).
Proof. unfold capacity;cbn [subst_term];rewrite ArithmeticNumericEnvelopes.head_limit_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma numbers_sub B R a av b bv c cv f:subst_formula f (numbers B R a av b bv c cv)=numbers (subst_term f B) (subst_term f R) (subst_term f a) (subst_term f av)
 (subst_term f b) (subst_term f bv) (subst_term f c) (subst_term f cv).
Proof. unfold numbers;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma limited_sub r a av b bv c cv f:subst_formula f (limited r a av b bv c cv)=limited (subst_term f r) (subst_term f a) (subst_term f av)
 (subst_term f b) (subst_term f bv) (subst_term f c) (subst_term f cv).
Proof. unfold limited;cbn [subst_formula subst_term];rewrite capacity_sub;reflexivity. Qed.
Definition local K a av b bv c cv:=numbers (syntax_bound K) (syntax_table K) a av b bv c cv.
Lemma local_ren K a av b bv c cv f:rename_formula f (local K a av b bv c cv)=local (rename_parameters f K) (rename_term f a) (rename_term f av) (rename_term f b) (rename_term f bv) (rename_term f c) (rename_term f cv).
Proof. apply numbers_ren. Qed.
Lemma local_sub K a av b bv c cv f:subst_formula f (local K a av b bv c cv)=local (subst_parameters f K) (subst_term f a) (subst_term f av) (subst_term f b) (subst_term f bv) (subst_term f c) (subst_term f cv).
Proof. apply numbers_sub. Qed.
Definition point S K n D U V r c cv a av b bv:=And (parts S n D U V cv a av b bv) (And (local K a av b bv c cv) (limited r a av b bv c cv)).
Definition result S K n D U V r c cv:=exists_block 4 (capacity r)
 (point (up_parameters 4 S) (up_parameters 4 K) (up 4 n) (up 4 D) (up 4 U) (up 4 V) (up 4 r) (up 4 c) (up 4 cv) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma result_ren S K n D U V r c cv g:rename_formula g (result S K n D U V r c cv)=
 result (rename_parameters g S) (rename_parameters g K) (rename_term g n) (rename_term g D) (rename_term g U) (rename_term g V) (rename_term g r) (rename_term g c) (rename_term g cv).
Proof. unfold result,point;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];rewrite ArithmeticTypedSourceProductTyping.components_rename,local_ren,limited_ren,capacity_ren,
 !up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G S K n D U V r c cv a av b bv (H:derives G (point S K n D U V r c cv a av b bv)) (MK:derives G (conditions K)):
 derives G (result S K n D U V r c cv).
Proof.
 pose proof (and_right _ _ _ H) as C;pose proof (and_left _ _ _ C) as N;pose proof (and_right _ _ _ C) as L.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>bv|1=>b|2=>av|_=>a end)).
 - intros [|[|[|[|i]]]] Hi;try lia.
   + eapply transitive;[eapply (ArithmeticTypedSortRule.numeral_value _ _ _ b bv);[exact (original_model _ _ MK)|get N]|get L].
   + get L.
   + eapply transitive;[eapply (ArithmeticTypedSortRule.numeral_value _ _ _ a av);[exact (original_model _ _ MK)|get N]|get L].
   + get L.
 - unfold point;cbn [subst_formula];rewrite ArithmeticTypedSourceProductTyping.components_subst,local_sub,limited_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up;exact H.
Defined.
Definition product G S K n D U V r c cv (MS:derives G (conditions S)) (MK:derives G (conditions K)) (RW:derives G (Le (capacity r) (syntax_bound K)))
 (GR:derives G (natf S c cv)) (C:derives G (Le cv r)) (TY:derives G (typing S n D (pi U V) (sort c))) (NF:derives G (normal S n (pi U V))):
 derives G (result S K n D U V r c cv).
Proof.
 pose (L:=ArithmeticTypedSourcePackets.bound S).
 pose proof (push 4 L G _ MS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 pose proof (push 4 L G _ MK) as PK;unfold raise in PK;rewrite conditions_rename in PK.
 pose proof (push 4 L G _ RW) as PR;unfold raise in PR;cbn [rename_formula] in PR;rewrite capacity_ren in PR.
 pose proof (push 4 L G _ C) as PC;pose proof (push 4 L G _ GR) as PG;unfold raise,natf in PG;rewrite ArithmeticCheckerFacts.fact_rename in PG.
 eapply (eliminate 4 L);[|exact (ArithmeticTypedSourceProductTyping.expose _ _ _ _ _ _ _ _ MS NF GR TY)].
 unfold raise;rewrite result_ren.
 eapply (pack _ _ _ _ _ _ _ _ _ _ (Var 3) (Var 2) (Var 1) (Var 0));[|apply under;exact PK].
 apply and_intro;[apply here|]. eapply (recover _ (up_parameters 4 S) (up_parameters 4 K));[apply under;exact PS|apply under;exact PK|apply under;exact PC|apply under;exact PR|].
 match goal with |-derives (?X::?J) _=>pose proof (here J X) as Q end.
 apply and_intro;[get Q|apply and_intro;[get Q|apply and_intro;[apply under;exact PG|get Q]]].
Defined.
End ArithmeticFusedSpineProductGrades.
Print Assumptions ArithmeticFusedSpineProductGrades.recover.
Print Assumptions ArithmeticFusedSpineProductGrades.product.
