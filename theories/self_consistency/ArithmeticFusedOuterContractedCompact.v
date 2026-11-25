(** Generate the compact application row by atomic substitution in a fresh
    sufficiently large worker followed by rank-one replay at the actual source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticHereditaryConstructors
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticTypedModelSyntax ArithmeticModelCarrier ArithmeticNormalViews ArithmeticFusedZeroApplication
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticFactTransport ArithmeticJointApplicationBounds ArithmeticCallBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice
 ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyAtomicResult ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyAtomicPrice ArithmeticTermTowerBounds
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneReentry ArithmeticContextInsertionSyntax ArithmeticFormulaActions.
Module ArithmeticFusedOuterContractedCompact.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module RH:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module Atom:=ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Module M:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation en:=ArithmeticHereditaryNormalSyntax.environment. Local Abbreviation cp:=ArithmeticHereditaryProgram.query.
Local Abbreviation subst0:=ArithmeticHereditaryProgram.SubstituteForm. Local Abbreviation ap:=ArithmeticHereditaryProgram.Apply.
Local Abbreviation rep:=ArithmeticHereditaryProgram.Replace. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition inputs K m k n E f u D h U:=And (RH.room K K m)
 (And (Le n m) (And (Le k m) (And (Le E m) (And (Le (app f u) m)
 (And (scoped K n k E) (And (en K n E)
 (And (fact (syntax_table K) (Succ (syntax_bound K)) Scope [k;app f u])
 (And (replaced K one n E f (lam D h)) (And (replaced K one n E u U) (Not (lambda U))))))))))).
Lemma inputs_ren K m k n E f u D h U i:rename_formula i (inputs K m k n E f u D h U)=
 inputs (rename_parameters i K)(rn i m)(rn i k)(rn i n)(rn i E)(rn i f)(rn i u)(rn i D)(rn i h)(rn i U).
Proof. unfold inputs,Not;cbn [rename_formula];rewrite RH.room_ren,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 fact_rename,!replaced_rename,lambda_rename;cbn [map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition outer K n E f u D h U:=let w:=worker_bound K in let b:=code w in sum
 [syntax_bound K;normal_bound K;w;entry_bound K;it 466 w;cp ap [one;n;lam D h;U;b];cp rep [one;n;E;app f u;b]].
Lemma outer_ren K n E f u D h U i:rn i (outer K n E f u D h U)=outer (rename_parameters i K)(rn i n)(rn i E)(rn i f)(rn i u)(rn i D)(rn i h)(rn i U).
Proof. unfold outer,sum,cp;cbn [fold_right rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename,
 !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition result K n E f u:=BEx (worker_bound K) (replaced (rename_parameters Datatypes.S K) one (shift_term n)(shift_term E)
 (app (shift_term f)(shift_term u))(Var 0)).
Lemma result_ren K n E f u i:rename_formula i (result K n E f u)=result (rename_parameters i K)(rn i n)(rn i E)(rn i f)(rn i u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename,parameters_shift;
 cbn [rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.

Definition collect G K n E f u y (row:derives G (replaced K one n E (app f u) y)):derives G (result K n E f u).
Proof.
 apply (ex_intro _ _ y);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite replaced_subst,parameters_inst,
 ArithmeticContextInsertionSyntax.binary_subst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact (ArithmeticJointApplicationBounds.worker_field _ K rep [one;n;E;app f u;y] 4 row)|exact row].
Defined.

Definition observed G K J m k n E f u D h U y (d:derives G (inputs K m k n E f u D h U))
 (mj:derives G (conditions J)) (ws:derives G (Le (syntax_bound K) (syntax_bound J)))
 (wn:derives G (Le (normal_bound K) (normal_bound J))) (ww:derives G (Le (worker_bound K) (worker_bound J)))
 (we:derives G (Le (entry_bound K) (entry_bound J)))
 (qa:derives G (Le (cp ap [one;n;lam D h;U;y]) (worker_bound J)))
 (qr:derives G (Le (cp rep [one;n;E;app f u;y]) (worker_bound J)))
 (single:derives G (Atom.observed J Zero n h U y)):derives G (result K n E f u).
Proof.
 pose (rr:=and_left _ _ _ d). pose (mk:=and_left _ _ _ rr).
 pose (copy:=ArithmeticTypedDestinationCarriers.worker G K J).
 assert (room:derives G (RH.room J K m)) by
 (unfold RH.room;repeat first [exact mj|exact mk|exact ws|exact ww|field rr|apply and_intro]).
 eapply collect. eapply (ArithmeticFusedRankOneReentry.recover G J K m n k E (app f u) y);[exact room|field d|field d|field d|field d| | | |].
 - apply (copy ArithmeticHereditaryProgram.EnvScope [n;k;E] mk mj ws ww);field d.
 - eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact mk|exact mj|exact ws|exact wn|exact we|field d].
 - eapply ArithmeticModelCarrier.original_fact;[exact ws|exact (original_model _ _ mk)|exact (original_model _ _ mj)|field d].
 - eapply (ArithmeticHereditaryConstructors.replace_application G _ _ _ _ one n E f u (lam D h) U y).
   + exact (worker_model _ _ mj).
   + apply (copy rep _ mk mj ws ww);field d.
   + apply (copy rep _ mk mj ws ww);field d.
   + exact (ArithmeticHereditaryConstructors.apply_beta _ _ _ _ _ Zero n D h U y (worker_model _ _ mj) single qa).
   + exact qr.
Defined.
Definition paid K J n E f u D h U:=let w:=worker_bound K in And (conditions J)
 (And (Le (syntax_bound K) (syntax_bound J)) (And (Le (normal_bound K) (normal_bound J))
 (And (Le w (worker_bound J)) (And (Le (entry_bound K) (entry_bound J))
 (And (Le (it 466 w) (worker_bound J))
 (And (Le (cp ap [one;n;lam D h;U;code w]) (worker_bound J))
 (Le (cp rep [one;n;E;app f u;code w]) (worker_bound J)))))))).
Lemma paid_ren K J n E f u D h U i:rename_formula i (paid K J n E f u D h U)=
 paid (rename_parameters i K)(rename_parameters i J)(rn i n)(rn i E)(rn i f)(rn i u)(rn i D)(rn i h)(rn i U).
Proof. unfold paid;cbn [rename_formula];rewrite conditions_rename,ArithmeticTermTowerBounds.iterate_rename.
 unfold cp;rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition at_table G K J m k n E f u D h U (d:derives G (inputs K m k n E f u D h U))
 (p:derives G (paid K J n E f u D h U)):derives G (result K n E f u).
Proof.
 pose (rr:=and_left _ _ _ d). pose (mk:=and_left _ _ _ rr). pose (mj:=and_left _ _ _ p).
 assert (hd:derives G (replaced K one n E f (lam D h))) by (field d).
 assert (ar:derives G (replaced K one n E u U)) by (field d).
 pose (w:=worker_bound K).
 assert (wn:derives G (Le n w)) by exact (ArithmeticJointApplicationBounds.worker_field _ K rep [one;n;E;f;lam D h] 1 hd).
 assert (wu:derives G (Le U w)) by exact (ArithmeticJointApplicationBounds.worker_field _ K rep [one;n;E;u;U] 4 ar).
 assert (wh:derives G (Le h w)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   exact (ArithmeticJointApplicationBounds.worker_field _ K rep [one;n;E;f;lam D h] 4 hd). }
 assert (highenv:derives G (en J n E)) by
 (eapply (ArithmeticTypedDestinationCarriers.normal_environment G K J);[exact mk|exact mj|field p|field p|field p|field d]).
 assert (atJ:forall t z,derives G (replaced K one n E t z)->derives G (nf J n z)).
 { intros t z rz. eapply (ArithmeticHereditaryNormal.replace_normal G J one n E t z);[exact mj| |exact highenv].
   eapply (ArithmeticTypedDestinationCarriers.worker G K J rep);[exact mk|exact mj|field p|field p|exact rz]. }
 pose (children:=ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n D h
  (normal_model _ _ mj) (atJ _ _ hd)).
 assert (s:derives G (Atom.source J w Zero n h U)).
 { unfold Atom.source;apply and_intro;[exact mj|apply and_intro;[eapply ArithmeticWorkerBodyAtomicPrice.price;field p|]].
   apply and_intro;[apply zero|apply and_intro;[exact wn|apply and_intro;[exact wh|apply and_intro;[exact wu|apply and_intro]]]].
   - exact (and_right _ _ _ children).
   - eapply ArithmeticFusedZeroApplication.normal_nonlambda;[exact mj|exact (atJ _ _ ar)|field d]. }
 pose proof (renaming _ _ Datatypes.S d) as dd;rewrite inputs_ren in dd.
 pose proof (renaming _ _ Datatypes.S p) as pp;rewrite paid_ren in pp.
 eapply ex_elim;[exact (Atom.total G J w Zero n h U s)|]. unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?a::?H) _=>pose (fd:=under H a _ dd);pose (fw:=under H a _ pp);
  pose proof (here H a) as got end.
 pose (i:=Datatypes.S). eapply (observed _ (rename_parameters i K)(rename_parameters i J)(rn i m)(rn i k)(rn i n)(rn i E)(rn i f)(rn i u)(rn i D)(rn i h)(rn i U)(Var 0));
  [exact fd|field fw|field fw|field fw|field fw|field fw| | |field (and_right _ _ _ got)].
 - eapply transitive with (t:=cp ap [one;rn i n;lam (rn i D)(rn i h);rn i U;code (worker_bound (rename_parameters i K))]);[|field fw].
   unfold cp,ArithmeticCheckerProgram.invoke;repeat first [apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone];
   unfold w,shift_term in got;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in got;exact (and_left _ _ _ got).
 - eapply transitive with (t:=cp rep [one;rn i n;rn i E;app (rn i f)(rn i u);code (worker_bound (rename_parameters i K))]);[|field fw].
   unfold cp,ArithmeticCheckerProgram.invoke;repeat first [apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone];
   unfold w,shift_term in got;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in got;exact (and_left _ _ _ got).
Defined.
Definition generate G K m k n E f u D h U (d:derives G (inputs K m k n E f u D h U)):derives G (result K n E f u).
Proof.
 pose (W:=outer K n E f u D h U).
 eapply (ArithmeticFusedZeroModelChoice.typed G W).
 intros H i mv R N T A model storage. rewrite result_ren.
 pose proof (mv _ d) as dd;rewrite inputs_ren in dd.
 unfold W in model;rewrite outer_ren in model.
 pose (L:=outer (rename_parameters i K)(rn i n)(rn i E)(rn i f)(rn i u)(rn i D)(rn i h)(rn i U)).
 eapply (at_table H (rename_parameters i K)(M.instance L R N T A)(rn i m)(rn i k));[exact dd|].
 unfold paid;apply and_intro;[exact (M.ready _ _ _ _ _ _ model)|].
 cbn [M.instance syntax_bound normal_bound entry_bound worker_bound].
 unfold L. repeat first [ArithmeticFusedZeroSelection.pick|
  solve [eapply transitive;[|first [apply M.syntax_cover|apply M.normal_cover|apply M.entry_cover]];unfold outer;ArithmeticFusedZeroSelection.pick]|
  solve [unfold outer;ArithmeticFusedZeroSelection.pick]|apply and_intro].
Defined.
End ArithmeticFusedOuterContractedCompact.
Print Assumptions ArithmeticFusedOuterContractedCompact.generate.
