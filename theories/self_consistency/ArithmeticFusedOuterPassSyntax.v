(** A bounded induction on the original term for the three actual rows:
    raw simultaneous replacement, rank-one replacement and a greedy pass. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticInductionSyntax
 ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticWorkerBodyZeroSyntax.
Module ArithmeticFusedOuterPassSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Record system:=System {checker:parameters;raw_table:term;size0:term;syntax0:term;bound0:term;normal0:term;normal_size:term;pass_table:term;normal_syntax:term;normal_base:term}.
Definition pack K T (p:nat->term):=System K T (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7).
Definition pass S i:=match i with 0=>size0 S|1=>syntax0 S|2=>bound0 S|3=>normal0 S|4=>normal_size S|5=>pass_table S|6=>normal_syntax S|_=>normal_base S end.
Definition act f S:=System (map_parameters f (checker S)) (f (raw_table S)) (f (size0 S)) (f (syntax0 S)) (f (bound0 S))
 (f (normal0 S)) (f (normal_size S)) (f (pass_table S)) (f (normal_syntax S)) (f (normal_base S)).
Definition ren f:=act (rn f). Definition sub f:=act (sb f). Definition lift k:=act (up k).
Lemma act_comp f g S:act f (act g S)=act (fun t=>f (g t)) S.
Proof. unfold act;cbn [checker raw_table size0 syntax0 bound0 normal0 normal_size pass_table normal_syntax normal_base];rewrite map_parameters_compose;reflexivity. Qed.
Lemma act_ext f g S (h:forall t,f t=g t):act f S=act g S.
Proof. unfold act;f_equal;first [apply map_parameters_ext;exact h|apply h]. Qed.
Lemma lift_ren k S f:ren (ArithmeticClauseRenaming.lift_many k f) (lift k S)=lift k (ren f S).
Proof. unfold ren,lift;rewrite !act_comp;apply act_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma lift_sub k S f:sub (ArithmeticGroundHornSyntax.lifts k f) (lift k S)=lift k (sub f S).
Proof. unfold sub,lift;rewrite !act_comp;apply act_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma act_id S:act (fun t=>t) S=S.
Proof. destruct S;unfold act;cbn;rewrite map_parameters_identity;reflexivity. Qed.
Lemma lift_assign k S p:sub (ArithmeticLocalAssignments.assign k p) (lift k S)=S.
Proof. unfold sub,lift;rewrite act_comp;transitivity (act (fun t=>t) S);[apply act_ext;intro t;apply ArithmeticLocalAssignments.assign_up|apply act_id]. Qed.
Lemma inst_act S t:sub (replace_zero t) (ren Datatypes.S S)=S.
Proof. unfold sub,ren;rewrite act_comp;transitivity (act (fun t=>t) S);[apply act_ext;intro v;apply instantiate_shift_term|apply act_id]. Qed.
Lemma shift_act S f:ren (lift_rename f) (ren Datatypes.S S)=ren Datatypes.S (ren f S).
Proof. unfold ren;rewrite !act_comp;apply act_ext;intro t;apply ArithmeticFormulaActions.rename_shift. Qed.
Definition width S:=Add (worker_bound (checker S)) (ArithmeticParallelPassViewSyntax.radius (pass S)).
Definition worker S n E t v:=ArithmeticTypedEnvironmentSyntax.replaced (checker S) (Succ Zero) n E t v.
Definition raw S n E t x:=ArithmeticWorkerBodyZeroSyntax.raw (worker_bound (checker S)) (raw_table S) n E t x.
Definition env S n E:=ArithmeticHereditaryNormalSyntax.environment (checker S) n E.
Definition obs S n x z:=ArithmeticParallelPassObservation.obs (pass S) n x z.
Definition point S t n E x v z:=Imp (env S n E) (Imp (raw S n E t x) (Imp (worker S n E t v) (Imp (obs S n x z) (Eq v z)))).
Definition row S t:=alls 5 (width S) (point (lift 5 S) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property S:=row (ren Datatypes.S S) (Var 0).
Definition earlier S t:=before (property S) t.
Lemma point_bounded S t n E x v z:bounded (point S t n E x v z).
Proof. unfold point;repeat first [apply bounded_imp|apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply ArithmeticCheckerFacts.fact_bounded|
 apply ArithmeticParallelPassObservation.obs_bounded|constructor]. Qed.
Lemma point_ren S t n E x v z f:rename_formula f (point S t n E x v z)=point (ren f S) (rn f t) (rn f n) (rn f E) (rn f x) (rn f v) (rn f z).
Proof. unfold point,env,raw,ArithmeticWorkerBodyZeroSyntax.raw,worker,obs;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.environment_rename,
 ArithmeticRawReplacementProgram.fact_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticParallelPassObservation.obs_rename;reflexivity. Qed.
Lemma point_sub S t n E x v z f:subst_formula f (point S t n E x v z)=point (sub f S) (sb f t) (sb f n) (sb f E) (sb f x) (sb f v) (sb f z).
Proof. unfold point,env,raw,ArithmeticWorkerBodyZeroSyntax.raw,worker,obs;cbn [subst_formula];rewrite ArithmeticHereditaryNormalSyntax.environment_subst,
 ArithmeticRawReplacementProgram.fact_subst,ArithmeticTypedEnvironmentSyntax.replaced_subst,ArithmeticParallelPassObservation.obs_subst;reflexivity. Qed.
Lemma row_bounded S t:bounded (row S t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma row_ren S t f:rename_formula f (row S t)=row (ren f S) (rn f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,lift_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub S t f:subst_formula f (row S t)=row (sub f S) (sb f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,lift_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_property S t:inst t (property S)=row S t.
Proof. unfold inst,property;rewrite row_sub,inst_act;reflexivity. Qed.
Lemma property_ren S f:rename_formula (lift_rename f) (property S)=property (ren f S).
Proof. unfold property;rewrite row_ren,shift_act;reflexivity. Qed.
Lemma earlier_ren S t f:rename_formula f (earlier S t)=earlier (ren f S) (rn f t).
Proof. unfold earlier;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma past S:ArithmeticInductionSyntax.past (property S)=earlier (ren Datatypes.S S) (Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert,earlier;rewrite property_ren;reflexivity. Qed.
Definition use_row G S t n E x v z (h:derives G (row S t)) (en:derives G (env S n E)) (a:derives G (raw S n E t x))
 (b:derives G (worker S n E t v)) (o:derives G (obs S n x z)):derives G (Eq v z).
Proof.
 pose (p:=fun i=>match i with 0=>z|1=>v|2=>x|3=>E|_=>n end).
 assert (lim:forall i,i<5->derives G (Le (p i) (width S))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;unfold p,width.
   - eapply transitive;[exact (ArithmeticParallelPassViewSyntax.field G (pass S) n x z 2 o)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _
      (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [Succ Zero;n;E;t;v] 4 b)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact (ArithmeticRawReplacementConstructors.recursive_field _ _ _ _ [n;E;t;x] 3 a)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact (ArithmeticRawReplacementConstructors.recursive_field _ _ _ _ [n;E;t;x] 1 a)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact (ArithmeticRawReplacementConstructors.recursive_field _ _ _ _ [n;E;t;x] 0 a)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G (width S) _ p lim h) as rr;rewrite point_sub,lift_assign,ArithmeticLocalAssignments.assign_up in rr.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ rr en) a) b) o).
Defined.
Definition prior G S t a (h:derives G (earlier S t)) (small:derives G (Le (Succ a) t)):derives G (row S a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a h small) as r;rewrite inst_property in r;exact r. Defined.
End ArithmeticFusedOuterPassSyntax.
Print Assumptions ArithmeticFusedOuterPassSyntax.use_row.
