(** Construct both compact rows of an arbitrary-cutoff unit reindexing.
    The classifier is replayed from its original replacement. Its output in
    the construction worker is transferred back to the compact carrier at
    the same value by rank-zero replacement recovery. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetEnvironmentSetup ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax
 ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionOperations ArithmeticWorkerConstruction
 ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticScopeCarrier ArithmeticLookupScope ArithmeticModelCarrier
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedClosureBudget ArithmeticFusedClosureShiftModels ArithmeticFusedClosureShiftPrice
 ArithmeticUniformRawReplacement ArithmeticFusedZeroReentry ArithmeticFusedZeroSelection
 ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupReconstruction ArithmeticMappedLookupAgreement.
Module ArithmeticFusedCapturedReindexRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module M:=ArithmeticFusedClosureShiftModels.ArithmeticFusedClosureShiftModels.
Local Abbreviation K:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation b:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation scoped:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation sc J n t:=(ArithmeticCheckerFacts.fact (N.syntax_table J) (Succ (N.syntax_bound J)) ArithmeticCheckerProgram.Scope [n;t]).
Local Abbreviation fixed:=ArithmeticFusedFutureEnvironmentStep.fixed.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].

Definition inputs W L J m n k F a:=And (fixed W L J m) (And (scoped (K W) (Succ n) k F)
 (And (normal (K W) (Succ n) F) (And (sc J k a)
 (And (Le (Succ n) (b m)) (And (Le k (b m)) (And (Le F (b m)) (Le a (b m)))))))).
Lemma inputs_ren W L J m n k F a f:rename_formula f (inputs W L J m n k F a)=
 inputs (C.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (N.rename_parameters f J) (rn f m) (rn f n) (rn f k) (rn f F) (rn f a).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedFutureEnvironmentStep.fixed_ren,
 ArithmeticTypedEnvironmentSyntax.scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 ArithmeticCheckerFacts.fact_rename,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.

Definition prepare G O W L J m n k cxt F i a (fx:derives G (fixed W L J m))
 (mo:derives G (N.conditions O)) (width:derives G (Le (N.syntax_bound O) m))
 (scope_room:derives G (Le (ArithmeticScopeCarrier.scope_limit (N.syntax_bound O)) (N.syntax_bound (K W))))
 (ctx:derives G (ArithmeticCheckerFacts.fact (N.syntax_table O) (Succ (N.syntax_bound O)) ArithmeticCheckerProgram.Context [k;cxt]))
 (lk:derives G (ArithmeticTypedEnvironmentSyntax.lookup O cxt i a))
 (sf:derives G (scoped (K W) (Succ n) k F)) (nf:derives G (normal (K W) (Succ n) F))
 (bn:derives G (Le (Succ n) (b m))) (bf:derives G (Le F (b m))):derives G (inputs W L J m n k F a).
Proof.
 assert (hw:derives G (C.conditions W)) by (field fx).
 pose proof (C.source_conditions _ _ hw) as mk.
 assert (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field fx).
 assert (mj:derives G (N.conditions J)) by (field room).
 assert (sa:derives G (sc (K W) k a)) by
 (eapply ArithmeticLookupScope.scope_lookup;[exact scope_room|exact (N.original_model _ _ mo)|exact (N.original_model _ _ mk)|exact ctx|exact lk]).
 assert (price:derives G (Le (N.syntax_bound O) (b m))) by
 (eapply transitive;[exact width|apply ArithmeticFusedAtomicAppendBudget.original]).
 apply and_intro;[exact fx|apply and_intro;[exact sf|apply and_intro;[exact nf|apply and_intro]]].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ ArithmeticCheckerProgram.Scope [k;a]
    ltac:(field room) (N.original_model _ _ mk) (N.original_model _ _ mj) sa).
 - apply and_intro;[exact bn|apply and_intro].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;cxt] 0 ctx)|exact price].
   + apply and_intro;[exact bf|]. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [cxt;i;a] 2 lk)|exact price].
Defined.

Definition compact G W L J m n k F a z (h:derives G (inputs W L J m n k F a))
 (high:derives G (ArithmeticHereditaryFacts.fact (C.destination_table W) (Succ (C.destination_bound W))
   ArithmeticHereditaryProgram.Replace [Zero;Succ n;F;a;z])):derives G (run (K W) Zero (Succ n) F a z).
Proof.
 pose proof (and_left _ _ _ h) as fx.
 assert (hw:derives G (C.conditions W)) by (field fx).
 pose proof (C.source_conditions _ _ hw) as mk.
 assert (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field fx).
 assert (mj:derives G (N.conditions J)) by (field room).
 assert (sj:derives G (scoped J (Succ n) k F)) by
 (eapply (ArithmeticTypedDestinationCarriers.worker _ (K W) J ArithmeticHereditaryProgram.EnvScope);
 [exact mk|exact mj|field room|field room|field h]).
 assert (nj:derives G (normal J (Succ n) F)) by
 (eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact mk|exact mj|field room|field fx|field fx|field h]).
 eapply (ArithmeticFusedZeroReentry.recover G J (K W) (b m) (Succ n) k F a z).
 unfold ArithmeticFusedZeroReentry.inputs;apply and_intro;[exact mj|apply and_intro;[exact mk|apply and_intro]].
 - unfold ArithmeticUniformRawReplacement.inputs;do 7 (apply and_intro;[first [exact (N.original_model _ _ mj)|exact (N.worker_model _ _ mj)|exact sj|field h]|]);field h.
 - apply and_intro.
   + eapply (ArithmeticHereditaryCarrier.two_model_fact G (C.destination_bound W) (N.worker_bound J)
      (T.completion_bound (tr W)) (N.syntax_bound J) (T.completion_table (tr W)) (N.syntax_table J)
      (C.destination_table W) (N.worker_table J) ArithmeticHereditaryProgram.Replace [Zero;Succ n;F;a;z]);
     [field fx|field fx|exact (T.completion_model _ _ (C.transport_conditions _ _ hw))|exact (N.original_model _ _ mj)|
      exact (C.destination_model _ _ hw)|exact (N.worker_model _ _ mj)|exact high].
   + apply and_intro;[exact nj|apply and_intro;[exact (ArithmeticFusedAtomicAppendBudget.zero G J (K W) m room)|apply and_intro;field room]].
Defined.

Definition replacement G W L J m q n k E F a v c B (h:derives G (inputs W L J m n k F a))
 (credit:derives G (Le (Succ q) m)) (sv:derives G (stored (val m) q v))
 (ne:derives G (normal (K W) n E)) (rv:derives G (run (K W) Zero n E a v))
 (bc:derives G (Le c n)) (mp:derives G (T.mapped (tr W) c E F))
 (next:forall H f,move G H f->forall z,derives H (Le z (b (rn f m)))->
   derives H (run (K (C.rename_parameters f W)) Zero (Succ (rn f n)) (rn f F) (rn f a) z)->
   derives H (T.shifted (tr (C.rename_parameters f W)) (rn f c) (rn f v) z)->derives H (rename_formula f B)):
 derives G B.
Proof.
 assert (hw:derives G (C.conditions W)) by (field (and_left _ _ _ h)).
 assert (z:derives G (ArithmeticWorkerConstructionSyntax.replace_witness W Zero (Succ n) c F a v)).
 { eapply (ArithmeticWorkerConstruction.replace G ArithmeticWorkerConstructionMode.Mapped W Zero n E a v c F a);
   [exact hw|exact rv|exact ne|exact bc|eapply (ArithmeticFusedFutureEnvironmentStep.root G W n _ k F);[exact hw|field h]|exact mp| |apply eq_reflexivity].
   eapply transitive with (t:=N.worker_bound (K W));[exact (ArithmeticWorkerConstructionOperations.source_field G W ArithmeticHereditaryProgram.Replace [Zero;n;E;a;v] 3 rv)|
   exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ hw)]. }
 pose proof (renaming _ _ Datatypes.S h) as hh;rewrite inputs_ren in hh.
 pose proof (renaming _ _ Datatypes.S hw) as ww;rewrite C.conditions_rename in ww.
 pose proof (renaming _ _ Datatypes.S sv) as vv;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren in vv.
 pose proof (renaming _ _ Datatypes.S credit) as qq.
 eapply ex_elim;[exact z|].
 match goal with |-derives ?H _=>assert (mv:move G H Datatypes.S) by (intros X p;apply under,renaming;exact p) end.
 pose (W':=C.rename_parameters Datatypes.S W).
 match goal with |-derives ?H _=>assert (sz:derives H (T.shifted (tr W') (shift_term c) (shift_term v) (Var 0)))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply (next _ Datatypes.S mv (Var 0));[| |exact sz].
 - eapply (ArithmeticFusedClosureBudget.bound _ (shift_term m) (Succ (shift_term q)));[apply under;exact qq|].
   eapply (ArithmeticFusedClosureBudget.term_shift _ (T.completion_bound (tr W')) (T.completion_table (tr W')) _ (shift_term q) (shift_term c) (shift_term v));
   [eapply T.completion_model;eapply C.transport_conditions;apply under;exact ww|exact sz|apply under;exact vv].
 - eapply (compact _ W' (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L) (N.rename_parameters Datatypes.S J)
   (shift_term m) (shift_term n) (shift_term k) (shift_term F) (shift_term a));
   [apply under;exact hh|eapply and_left;eapply and_right;apply here].
Defined.

Definition lookup_shift G W c E F i x y (hw:derives G (C.conditions W)) (mp:derives G (T.mapped (tr W) c E F))
 (gx:derives G (get (K W) E i x)) (gy:derives G (get (K W) F i y)):derives G (T.shifted (tr W) c x y).
Proof.
 pose proof (C.transport_conditions _ _ hw) as mt.
 exact (ArithmeticMappedLookupAgreement.lookup_naturality G (T.base (tr W)) (T.lookup_bound (tr W)) (T.lookup_table (tr W))
   c E F i x y (T.map_conditions _ _ mt) (T.lookup_model _ _ mt) (T.lookup_capacity _ _ mt) mp
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.EnvGet [E;i;x] hw gx)
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.EnvGet [F;i;y] hw gy)).
Defined.

Definition lookup G W L J m n k E F i x c a B (h:derives G (inputs W L J m n k F a))
 (bi:derives G (Le (Succ i) k)) (gx:derives G (get (K W) E i x)) (mp:derives G (T.mapped (tr W) c E F))
 (next:forall H f,move G H f->forall y,derives H (Le y (b (rn f m)))->
   derives H (get (K (C.rename_parameters f W)) (rn f F) (rn f i) y)->
   derives H (T.shifted (tr (C.rename_parameters f W)) (rn f c) (rn f x) y)->derives H (rename_formula f B)):derives G B.
Proof.
 pose proof (and_left _ _ _ h) as fx.
 assert (hw:derives G (C.conditions W)) by (field fx).
 assert (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field fx).
 apply (M.allocate G J (K W) m B room);intros H f mv X mx.
 pose proof (mv _ h) as hh;rewrite inputs_ren in hh.
 pose proof (mv _ bi) as ii.
 pose (W':=C.rename_parameters f W). pose (b':=b (rn f m)).
 pose proof (M.scope H (K W') b' X mx (Succ (rn f n)) (rn f k) (rn f F) ltac:(field hh)
  ltac:(field hh) ltac:(field hh) ltac:(field hh)) as sf.
 pose proof (ArithmeticEnvironmentLookupTotality.lookup_total H (ArithmeticFusedClosureShiftPrice.seed b') (N.syntax_table (K W'))
   (Succ (N.syntax_bound (K W'))) X (N.worker_bound (K W')) (N.worker_table (K W')) (rn f F) (Succ (rn f n)) (rn f k) (rn f i)
   ltac:(field mx) (N.worker_model _ _ (and_left _ _ _ mx)) ltac:(eapply transitive with (t:=ArithmeticFusedClosureShiftPrice.cost b');
   [unfold ArithmeticFusedClosureShiftPrice.cost;ArithmeticFusedZeroSelection.pick|field mx]) sf ii) as found.
 eapply ex_elim;[exact found|];unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (g:=fun j=>Datatypes.S (f j)).
 match goal with |-derives ?H' _=>assert (mv2:move G H' g)
 by (intros P dp;unfold g;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply under,renaming;exact (mv _ dp)) end.
 pose proof (mv2 _ h) as h2;rewrite inputs_ren in h2.
 pose proof (mv2 _ hw) as w2;rewrite C.conditions_rename in w2.
 pose proof (mv2 _ gx) as x2;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in x2.
 pose proof (mv2 _ mp) as p2;rewrite T.mapped_rename in p2.
 assert (composed:C.rename_parameters Datatypes.S W'=C.rename_parameters g W).
 { unfold W',C.rename_parameters;rewrite (C.map_parameters_compose W (rn Datatypes.S) (rn f));apply C.map_parameters_ext;intro t;exact (rename_term_comp t Datatypes.S f). }
 match goal with |-derives ?H' _=>assert (y2:derives H' (get (K (C.rename_parameters g W)) (rn g F) (rn g i) (Var 0)))
 by (rewrite <-composed;unfold g;rewrite <-(rename_term_comp F Datatypes.S f),<-(rename_term_comp i Datatypes.S f);eapply and_right;apply here) end.
 eapply (next _ g mv2 (Var 0));[|exact y2|exact (lookup_shift _ _ _ _ _ _ _ _ w2 p2 x2 y2)].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;eapply ArithmeticEnvironmentLookupReconstruction.value_bound;
 [exact (N.worker_model _ _ (C.source_conditions _ _ w2))|exact y2]|field h2].
Defined.
End ArithmeticFusedCapturedReindexRow.
Print Assumptions ArithmeticFusedCapturedReindexRow.lookup.
Print Assumptions ArithmeticFusedCapturedReindexRow.replacement.
