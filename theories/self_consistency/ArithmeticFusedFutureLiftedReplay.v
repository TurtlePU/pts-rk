(** A binder's enlarged worker can be replayed into the original fixed
    compact worker. Both lookup and rank-one replacement return the same
    witnesses. The required capacities depend only on visible inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder
 ArithmeticLookupScope ArithmeticScopeCarrier ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticJointApplicationBounds ArithmeticHereditaryNormalOperations ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticJointEnvironment ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneReentry ArithmeticFusedZeroBinderBudget.
Module ArithmeticFusedFutureLiftedReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedRankOneEnvironmentReplay.ArithmeticFusedRankOneEnvironmentReplay.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ctx O k C:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]).
Local Abbreviation scope O k A:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Scope [k;A]).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition input O N K m k C n Z:=And (R.room N K m) (And (conditions O) (And (ctx O k C)
 (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound N)) (And (Le (syntax_bound O) m)
 (And (Le n m) (And (Le k m) (And (Le Z m) (And (scoped N n k Z) (normal N n Z))))))))).
Lemma input_ren O N K m k C n Z f:rename_formula f (input O N K m k C n Z)=input (rename_parameters f O) (rename_parameters f N) (rename_parameters f K)
 (rn f m) (rn f k) (rn f C) (rn f n) (rn f Z).
Proof. unfold input;cbn [rename_formula];rewrite R.room_ren,conditions_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticScopeCarrier.scope_limit_rename,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Definition replayed K n Z i A u V:=And (get K Z i u) (replaced K one n Z A V).
Lemma replayed_ren K n Z i A u V f:rename_formula f (replayed K n Z i A u V)=replayed (rename_parameters f K) (rn f n) (rn f Z) (rn f i) (rn f A) (rn f u) (rn f V).
Proof. unfold replayed;cbn [rename_formula];rewrite get_rename,replaced_rename;reflexivity. Qed.
Definition lookup_at_table G O N K m k C n Z i u X
 (H:derives G (input O N K m k C n Z)) (X0:derives G (E.table K (R.visible m) X))
 (bi:derives G (Le (Succ i) k)) (U:derives G (get N Z i u)):
 derives G (get K Z i u).
Proof.
 pose proof (and_intro _ _ _ (and_left _ _ _ H) X0) as mt.
 assert (inc:derives G (Le m (R.visible m))) by (eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
 assert (ei:derives G (E.inputs N (R.visible m) n k Z)) by
  (unfold E.inputs;repeat first [field H|solve [eapply transitive;[|exact inc];field H]|apply and_intro]).
 exact (E.lookup _ N K (R.visible m) X n k Z i u (R.environment _ _ _ _ _ mt) ei bi U).
Defined.
Definition recover_lookup G O N K m k C n Z i u (H:derives G (input O N K m k C n Z))
 (bi:derives G (Le (Succ i) k)) (U:derives G (get N Z i u)):derives G (get K Z i u).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite input_ren in HH.
 pose proof (renaming _ _ Datatypes.S bi) as BB.
 pose proof (renaming _ _ Datatypes.S U) as UU;rewrite get_rename in UU.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (E.seed (R.visible m)) (syntax_table K)
  (Succ (syntax_bound K)) (Succ (E.seed (R.visible m))))|].
 unfold shift_formula;rewrite get_rename.
 eapply (lookup_at_table _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S N)
  (rename_parameters Datatypes.S K) (shift_term m) (shift_term k) (shift_term C) (shift_term n)
  (shift_term Z) (shift_term i) (shift_term u) (Var 0));
 [relax HH|unfold E.table,shift_term;rewrite <-R.visible_ren;eapply and_right;apply here|relax BB|relax UU].
Defined.
Definition at_table G O N K m k C n Z i A u V X (H:derives G (input O N K m k C n Z)) (X0:derives G (E.table K (R.visible m) X))
 (bi:derives G (Le (Succ i) k)) (L:derives G (lookup O C i A)) (U:derives G (get N Z i u)) (VV:derives G (replaced N one n Z A V)):derives G (replayed K n Z i A u V).
Proof.
 pose proof (and_left _ _ _ H) as rr;pose proof (and_left _ _ _ rr) as mn.
 assert (ba:derives G (Le A m)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ ArithmeticCheckerProgram.Lookup [C;i;A] 2 L)|field H]).
 assert (sa:derives G (scope N k A)) by (eapply (ArithmeticLookupScope.scope_lookup _ (syntax_bound O) (syntax_bound N) (syntax_table O) (syntax_table N) k C i A);
 [field H|exact (original_model _ O ltac:(field H))|exact (original_model _ _ mn)|field H|exact L]).
 pose proof (and_intro _ _ _ rr X0) as mt.
 assert (inc:derives G (Le m (R.visible m))) by (eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
 assert (ei:derives G (E.inputs N (R.visible m) n k Z)) by (unfold E.inputs;repeat first [field H|solve [eapply transitive;[|exact inc];field H]|apply and_intro]).
 assert (src:derives G (R.source N m A Zero n k Z V)).
 { unfold R.source;apply and_intro;[eapply left_equality;[apply symmetry,arithmetic,addition_zero|exact ba]|apply and_intro;[apply ArithmeticFusedZeroBinderBudget.initial;field H|]].
   repeat first [exact sa|exact VV|field H|apply and_intro]. }
 apply and_intro;[exact (E.lookup _ N K (R.visible m) X n k Z i u (R.environment _ _ _ _ _ mt) ei bi U)|exact (ArithmeticFusedRankOneReentry.with_table _ N K m X A Zero n k Z V mt src)].
Defined.
Definition recover G O N K m k C n Z i A u V (H:derives G (input O N K m k C n Z)) (bi:derives G (Le (Succ i) k))
 (L:derives G (lookup O C i A)) (U:derives G (get N Z i u)) (VV:derives G (replaced N one n Z A V)):derives G (replayed K n Z i A u V).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite input_ren in HH. pose proof (renaming _ _ Datatypes.S bi) as BB.
 pose proof (renaming _ _ Datatypes.S L) as LL;rewrite lookup_rename in LL. pose proof (renaming _ _ Datatypes.S U) as UU;rewrite get_rename in UU.
 pose proof (renaming _ _ Datatypes.S VV) as V0;rewrite replaced_rename in V0.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (E.seed (R.visible m)) (syntax_table K) (Succ (syntax_bound K)) (Succ (E.seed (R.visible m))))|];unfold shift_formula;rewrite replayed_ren.
 eapply (at_table _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S K) (shift_term m) (shift_term k) (shift_term C)
 (shift_term n) (shift_term Z) (shift_term i) (shift_term A) (shift_term u) (shift_term V) (Var 0));[apply under;exact HH|unfold E.table,shift_term;rewrite <-R.visible_ren;eapply and_right;apply here|apply under;exact BB|apply under;exact LL|apply under;exact UU|apply under;exact V0].
Defined.
Definition lifted K n k Z Y:=And (E.lifted K n k Z Y) (normal K (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Lemma lifted_ren K n k Z Y f:rename_formula f (lifted K n k Z Y)=lifted (rename_parameters f K) (rn f n) (rn f k) (rn f Z) (rn f Y).
Proof. unfold lifted;cbn [rename_formula];rewrite E.lifted_ren,ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Definition lift_at G O N K m k C n Z Y X (H:derives G (input O N K m k C n Z)) (X0:derives G (E.table K (R.visible m) X))
 (L:derives G (scoped K n k Z)) (NF:derives G (normal K n Z)) (SH:derives G (ArithmeticSupportedLiftResult.shifted N Z Y)):derives G (lifted K n k Z Y).
Proof.
 pose proof (and_left _ _ _ H) as rr;pose proof (and_intro _ _ _ rr X0) as mt.
 assert (inc:derives G (Le m (R.visible m))) by (eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
 assert (ei:derives G (E.inputs N (R.visible m) n k Z)) by (unfold E.inputs;repeat first [field H|solve [eapply transitive;[|exact inc];field H]|apply and_intro]).
 pose proof (E.lift _ N K (R.visible m) X n k Z Y (R.environment _ _ _ _ _ mt) ei SH) as out.
 apply and_intro;[exact out|eapply ArithmeticHereditaryNormalOperations.lifted_normal;[field rr| | |exact NF|field out]].
 - exact (ArithmeticJointApplicationBounds.worker_field _ K ArithmeticHereditaryProgram.EnvScope [n;k;Z] 0 L).
 - exact (ArithmeticJointApplicationBounds.worker_field _ K ArithmeticHereditaryProgram.EnvScope [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted Y] 2 (and_right _ _ _ out)).
Defined.
Definition advance G O N K m k C n Z Y (H:derives G (input O N K m k C n Z)) (L:derives G (scoped K n k Z)) (NF:derives G (normal K n Z))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N Z Y)):derives G (lifted K n k Z Y).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite input_ren in HH. pose proof (renaming _ _ Datatypes.S L) as LL;rewrite scoped_rename in LL.
 pose proof (renaming _ _ Datatypes.S NF) as NN;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in NN. pose proof (renaming _ _ Datatypes.S SH) as SS;rewrite ArithmeticSupportedLiftResult.shifted_rename in SS.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (E.seed (R.visible m)) (syntax_table K) (Succ (syntax_bound K)) (Succ (E.seed (R.visible m))))|];unfold shift_formula;rewrite lifted_ren.
 eapply (lift_at _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S K) (shift_term m) (shift_term k) (shift_term C) (shift_term n) (shift_term Z) (shift_term Y) (Var 0));
 [apply under;exact HH|unfold E.table,shift_term;rewrite <-R.visible_ren;eapply and_right;apply here|apply under;exact LL|apply under;exact NN|apply under;exact SS].
Defined.
End ArithmeticFusedFutureLiftedReplay.
Print Assumptions ArithmeticFusedFutureLiftedReplay.recover.
Print Assumptions ArithmeticFusedFutureLiftedReplay.recover_lookup.

Print Assumptions ArithmeticFusedFutureLiftedReplay.advance.
