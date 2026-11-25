(** Activate the closure at its actual physical prefix. The same enlarged
    insertion allowance pays the observer's span and the two execution ticks. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticStandardTraceViews ArithmeticBinaryConstructors
 ArithmeticWorkerConstructionSetup ArithmeticBinderPrefixes ArithmeticOffsetIdentityBudget ArithmeticFusedZeroSelection
 ArithmeticFusedSourceRange ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureMapChoice ArithmeticFusedCapturedCall ArithmeticFusedCapturedPrefix
 ArithmeticFusedCapturedActivation ArithmeticFusedMemoryResult ArithmeticFusedBinderAssembly ArithmeticFusedBinderOutputs
 ArithmeticTypingLocalConstructors ArithmeticNormalizedProgram ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureSourceMemory
 ArithmeticFusedWorkerRow ArithmeticFusedWorkerLeaves ArithmeticFusedPhysicalPrices ArithmeticFusedEnvironmentWidth
 ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticTypedProductGrades ArithmeticTypedRankDescent ArithmeticDiscreteOrder ArithmeticTypingFunctionality
 ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticArgumentPruning
 ArithmeticFusedZeroFrameWitnesses ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticFusedFutureBinderInputs
 ArithmeticFusedZeroSelectionActions ArithmeticTypedReplacementSyntax ArithmeticFormulaActions.

Module ArithmeticFusedMemoryActivation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module A:=ArithmeticFusedCapturedActivation.ArithmeticFusedCapturedActivation.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation app:=(ArithmeticCheckerProgram.binary TApp).
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Local Abbreviation source_limit:=ArithmeticFusedSourceRange.reserve.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].

Definition charge O:=Succ (Succ (normal_bound O)).
Definition strict_credit G O M e j budget (step:derives G (Le (Succ (normal_bound O)) M))
 (paid:derives G (Le (source_limit e M (Succ j)) budget)):
 derives G (Le (source_limit (Add (charge O) e) M j) budget).
Proof. eapply transitive;[apply ArithmeticFusedSourceRange.debit,ArithmeticSuccessorDeductions.successor_monotone;exact step|exact paid]. Defined.
Definition charges G O s v (aligned:tick v=passed v) (started:derives G (start s v))
 (paid:derives G (Le (charge O) (remaining v))):
 derives G (And (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s)) (Le (normal_bound O) (remaining v))).
Proof.
 apply and_intro.
 - eapply left_equality with (s:=Add (tick v) (charge O)).
   + unfold charge;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
     apply ArithmeticEquality.successor;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
     apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor.
   + rewrite aligned;eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact paid|field started].
 - eapply transitive;[do 2 apply successor_right;apply reflexive|exact paid].
Defined.
Definition wellformed G s v (started:derives G (start s v)):derives G (ArithmeticFusedCapturedCall.target_wf s v).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ started)))) as frame0.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0)))) as prefixes.
 eapply ArithmeticBinderPrefixes.first;[apply ArithmeticEquality.symmetry;field prefixes|
    field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prefixes)))].
Defined.
Definition nonliteral G s v f arg (started:derives G (start s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))):derives G (Not (lambda f)).
Proof.
 pose proof (and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v started)) as model.
 pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp _ _ _ _ _ (arity v) _ ltac:(discriminate) model nf) as atomic.
 pose proof (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (arity v) f arg model atomic) as child.
 eapply ArithmeticStandardTraceViews.atomic_nonlambda;[exact model|exact (and_left _ _ _ child)].
Defined.
(** Invert the original classified product once. The domain/range grades in
    its formation row agree with the grades in the application row. *)
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Definition grade_value G S k D t a va a' va'
 (m:derives G (conditions S)) (t0:derives G (ty S k D t (sort a))) (t1:derives G (ty S k D t (sort a')))
 (g0:derives G (grd S a va)) (g1:derives G (grd S a' va')):derives G (Eq va va').
Proof.
 pose proof (ArithmeticTypingFunctionality.grade_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ m) (normal_model _ _ m) t0 t1) as ea.
 eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model _ _ m)|exact g0|].
 eapply ArithmeticFactTransport.transport;[|exact g1].
 exact (ArithmeticEquality.symmetry _ _ _ ea,(eq_reflexivity _ _,tt)).
Defined.
Definition component_max G S k D U V a va b vb olda oldva oldb oldvb cv
 (m:derives G (conditions S)) (ta:derives G (ty S k D U (sort a))) (tb:derives G (ty S (Succ k) (ext D U) V (sort b)))
 (ga:derives G (grd S a va)) (gb:derives G (grd S b vb))
 (rows:derives G (ArithmeticTypedSourceProductTyping.components S k D U V cv olda oldva oldb oldvb)):
 derives G (ArithmeticFusedBinderAssembly.maximum S va vb cv).
Proof.
 pose proof (grade_value G S k D U olda oldva a va m ltac:(field rows) ta ltac:(field rows) ga) as ea.
 pose proof (grade_value G S (Succ k) (ext D U) V oldb oldvb b vb m ltac:(field rows) tb ltac:(field rows) gb) as eb.
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rows)))].
 exact (ArithmeticEquality.successor _ _ _ ea,(eb,(eq_reflexivity _ _,tt))).
Defined.
Definition source_maximum G S k D U V a va b vb c cv
 (m:derives G (conditions S)) (ta:derives G (ty S k D U (sort a))) (tb:derives G (ty S (Succ k) (ext D U) V (sort b)))
 (ga:derives G (grd S a va)) (gb:derives G (grd S b vb))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal S k (pi U V)))
 (gc:derives G (grd S c cv)) (sorted:derives G (ty S k D (pi U V) (sort c))):
 derives G (ArithmeticFusedBinderAssembly.maximum S va vb cv).
Proof.
 pose (L:=ArithmeticTypedSourcePackets.bound S).
 pose proof (ArithmeticTypedSourceProductTyping.expose G S k D U V c cv m normal gc sorted) as rows.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact rows].
 unfold ArithmeticQuantifierBlocks.raise,ArithmeticFusedBinderAssembly.maximum;rewrite ArithmeticCheckerFacts.fact_rename.
 eapply (component_max _ (up_parameters 4 S) (ArithmeticClauseFormula.up 4 k) (ArithmeticClauseFormula.up 4 D)
   (ArithmeticClauseFormula.up 4 U) (ArithmeticClauseFormula.up 4 V)
   (ArithmeticClauseFormula.up 4 a) (ArithmeticClauseFormula.up 4 va) (ArithmeticClauseFormula.up 4 b) (ArithmeticClauseFormula.up 4 vb)
   (Var 3) (Var 2) (Var 1) (Var 0) (ArithmeticClauseFormula.up 4 cv)).
 - apply under;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 L G _ m) as h;unfold ArithmeticQuantifierBlocks.raise in h;rewrite conditions_rename in h;exact h.
 - apply under;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 L G _ ta) as h;unfold ArithmeticQuantifierBlocks.raise in h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - apply under;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 L G _ tb) as h;unfold ArithmeticQuantifierBlocks.raise in h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - apply under;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 L G _ ga) as h;unfold ArithmeticQuantifierBlocks.raise,grd in h;rewrite ArithmeticCheckerFacts.fact_rename in h;exact h.
 - apply under;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 L G _ gb) as h;unfold ArithmeticQuantifierBlocks.raise,grd in h;rewrite ArithmeticCheckerFacts.fact_rename in h;exact h.
 - apply here.
Defined.
Local Definition with_choices G S0 J r k D T n X goal
 (cl:derives G (ArithmeticTypedEnvironmentSyntax.classified S0 r k D T))
 (quote0:derives G (ArithmeticQuoteOutputSyntax.certificate true (normal_bound J) (normal_table J) n X))
 (use:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall c cv d,
   derives K (ArithmeticTypedEnvironmentSyntax.class_point (rename_parameters f S0)
     (rename_term f r) (rename_term f k) (rename_term f D) (rename_term f T) c cv)->
   derives K (ArithmeticFusedBinderAssembly.read (rename_parameters f J) (rename_term f n) (rename_term f X) d)->
   derives K (rename_formula f goal)):derives G goal.
Proof.
 unfold ArithmeticTypedEnvironmentSyntax.classified in cl.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact cl].
 match goal with |- derives (?cp::?ctx) _ =>
 pose (m2:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticTypedEnvironmentSyntax.range S0) G cp);
 pose proof (m2 _ quote0) as qr;
 rewrite ArithmeticQuoteOutputSyntax.certificate_rename in qr;
 eapply ex_elim;[exact qr|];
 match goal with |-derives (?entry::?xs) _=>
   assert (m1:ArithmeticFusedZeroFrameWitnesses.move (cp::ctx) (entry::xs) Datatypes.S)
      by (intros P h;apply under;exact (renaming _ _ Datatypes.S h));
   assert (move:ArithmeticFusedZeroFrameWitnesses.move G (entry::xs) (fun j=>Datatypes.S (2+j)))
      by (intros P h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (m2 _ h)));
   pose proof (m1 _ (here ctx cp)) as selected;
   unfold shift_formula,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp;
   eapply (use _ (fun j=>Datatypes.S (2+j)) move (Var 2) (Var 1) (Var 0))
 end end.
 - rewrite ArithmeticTypedEnvironmentSyntax.class_point_rename in selected.
   assert (pp:rename_parameters Datatypes.S (up_parameters 2 S0)=rename_parameters (fun j=>Datatypes.S (2+j)) S0).
   { unfold up_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp. }
   rewrite pp in selected;unfold ArithmeticClauseFormula.up in selected;rewrite !ArithmeticEquality.rename_term_comp in selected;exact selected.
 - match goal with |-derives (?entry::?ctx) _=>
   pose proof (and_right _ _ _ (and_right _ _ _ (here ctx entry))) as rd end.
   match type of rd with derives _ ?src=>match goal with |-derives _ ?dst=>
   assert (same:src=dst) by (unfold ArithmeticFusedBinderAssembly.read,shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity);
   rewrite <-same;exact rd end end.
Defined.
Section Frame.
Variables (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation limit:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation current:= (R.facts ready R.Started).
Local Ltac canonical :=
 pose proof (R.width_eq ready) as hw;pose proof (R.bound_eq ready) as hm;pose proof (R.price_eq ready) as hp;
 destruct s as [S N W maps tables R0 Nc Rw Iw q C0 D0 width m credit horizon];
 cbn [ArithmeticFusedFutureFrameEntries.width bound duration price] in hw,hm,hp;subst width m credit.
Local Ltac frame_facts:=first [exact (R.facts ready R.Started)|exact (R.facts ready R.Funding)|
 exact (R.facts ready R.SourceFloor)|exact (R.facts ready R.Profile)|exact (R.facts ready R.Window)|
 exact (ArithmeticFusedFutureGuardedFrame.ordinary_storage _ _ _ (R.facts ready R.Retained))].
Definition source_fact op xs (h:derives G (ArithmeticCheckerFacts.fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) op xs)):
 derives G (ArithmeticCheckerFacts.fact (syntax_table (interpretation s)) (Succ (syntax_bound (interpretation s))) op xs).
Proof.
 canonical;eapply ArithmeticFusedFuturePhysicalAssembly.source_fact;first [exact h|frame_facts].
Defined.
Definition product_query f T X Y c
 (src:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (bx:derives G (Le (pi X Y) (price s))) (bc:derives G (Le (sort c) (price s))):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
   [depth v;context v;pi X Y;sort c]) (normal_bound (interpretation s))).
Proof.
 apply ArithmeticFusedWorkerLeaves.typing_fit with (B:=price s);[|exact bx|exact bc].
 assert (room:derives G (ArithmeticFusedWorkerRow.room (interpretation s) (price s) one (depth v) (context v) (env v) f T)).
 { canonical;eapply ArithmeticFusedFuturePhysicalAssembly.room;first [exact src|frame_facts]. }
 field room.
Defined.
Definition quote X (bx:derives G (Le X limit))
 (nx:derives G (ArithmeticHereditaryNormalSyntax.normal (interpretation s) (depth v) X)):
 derives G (ArithmeticQuoteOutputSyntax.certificate true (normal_bound (interpretation s)) (normal_table (interpretation s)) (depth v) X).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ current)) as specs.
 pose proof (and_left _ _ _ (and_right _ _ _ specs)) as interp.
 eapply (ArithmeticFusedDomainQuotation.quote G (interpretation s) limit);[exact (and_left _ _ _ (and_right _ _ _ interp))| | | |exact bx|exact nx].
 - eapply transitive with (t:=price s);[rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick|].
   canonical;eapply ArithmeticFusedFuturePhysicalAssembly.before;frame_facts.
 - eapply transitive with (t:=price s);[rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick|].
   canonical;eapply ArithmeticFusedFuturePhysicalAssembly.observed_normal;frame_facts.
 - eapply transitive with (t:=bound s);[|apply ArithmeticAdditionCancellation.extend_right].
   eapply left_equality;[apply arithmetic,addition_zero|exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w Z ready Zero (zero _ _))].
Defined.
Definition source_classified seed g f T u V arg
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f T u V))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))) (head:derives G (lambda u)):
 derives G (ArithmeticTypedEnvironmentSyntax.classified (classifier s) one (arity v) (domain v) T).
Proof.
 eapply imp_elim;[eapply imp_elim;[|exact (nonliteral G s v f arg current nf)]|exact head].
 field (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ fn))).
Defined.
Definition source_ranks seed g f A B u V arg a va b vb
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f (pi A B) u V))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))) (head:derives G (lambda u))
 (na:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) A))
 (ta:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) A (sort a)))
 (tb:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (Succ (arity v))
   (ArithmeticCheckerProgram.binary GExtend (domain v) A) B (sort b)))
 (ga:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) a va))
 (gb:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) b vb)):
 derives G (ArithmeticTypedProductGrades.bounds va vb one).
Proof.
 pose proof (R.facts ready R.Started) as started.
 eapply (ArithmeticTypedRankDescent.classified_bounds G (classifier s) one (arity v) (domain v) A B a va b vb);[field started|exact na|exact ta|exact tb|exact ga|exact gb|].
 exact (source_classified seed g f (pi A B) u V arg fn nf head).
Defined.
Variables (mo:derives G (conditions O)) (width0:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s))).
Definition requirements (time:derives G (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s)))
 (span:derives G (Le (normal_bound O) (remaining v))):A.requirements G O s v.
Proof.
 constructor;[rewrite (R.bound_eq ready);apply ArithmeticOffsetIdentityBudget.width_visible|
 exact (R.facts ready R.Funding)|exact (R.facts ready R.Started)|exact width0|exact time|exact span|exact mo|
 exact (R.facts ready R.Window)|exact (wellformed G s v (R.facts ready R.Started))].
Defined.
Definition funded (paid:derives G (Le (charge O) (remaining v))):A.requirements G O s v.
Proof.
 pose proof (charges G O s v (R.clock_eq ready) (R.facts ready R.Started) paid) as both.
 exact (requirements (and_left _ _ _ both) (and_right _ _ _ both)).
Defined.
Definition activate seed g f T u V arg X B r
 (paid:derives G (Le (charge O) (remaining v)))
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f T u V))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg)))
 (head:derives G (lambda u)) (eq:derives G (Eq V (pi X B)))
 (class:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v) (pi X B))):
 derives G (A.activated O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
   (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V r).
Proof.
 eapply A.activate;[exact (funded paid)| |exact eq|exact class].
 eapply imp_elim;[eapply imp_elim;[exact (and_right _ _ _ fn)|exact (nonliteral G s v f arg (R.facts ready R.Started) nf)]|exact head].
Defined.
(** The product is the classifier produced by the same rank-one computation.
    Its typing is reconstructed from the domain and range at that prefix. *)
Definition computed_product seed g f original_domain original_range u V X Y a b d va vb c cv r H0 VX VY
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f (pi original_domain original_range) u V))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0))
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) (Succ Zero)
   (arity v) (domain v) (depth v) (context v) (env v) original_domain (sort a) X VX))
 (ran:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) (Succ Zero)
   (Succ (arity v)) (ArithmeticCheckerProgram.binary GExtend (domain v) original_domain)
   (Succ (depth v)) (ArithmeticCheckerProgram.binary GExtend (context v) X) (ArithmeticLiftedEnvironmentSyntax.lifted H0)
   original_range (sort b) Y VY))
 (read:derives G (ArithmeticFusedBinderAssembly.read (interpretation s) (depth v) X d))
 (ga:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) a va))
 (gb:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) b vb))
 (gc:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) c cv))
 (mx:derives G (ArithmeticFusedBinderAssembly.maximum (classifier s) va vb cv))
 (rank:derives G (Le cv r))
 (room:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
   [depth v;context v;pi X Y;sort c]) (normal_bound (interpretation s)))):
 derives G (And (Eq V (pi X Y)) (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v) (pi X Y))).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ (R.facts ready R.Started))) as specs.
 pose proof (and_left _ _ _ (and_right _ _ _ specs)) as interp.
 pose proof (and_left _ _ _ (and_right _ _ _ interp)) as model.
 apply and_intro.
 - apply ArithmeticEquality.symmetry;eapply (ArithmeticFusedBinderOutputs.binder _ (interpretation s) false _ (depth v)
   (env v) original_domain original_range X Y H0 V);[exact model|eapply and_left;exact dom|exact shift|
   eapply and_left;exact ran|].
   eapply and_left;eapply and_right;do 3 eapply and_left;exact fn.
 - eapply ArithmeticTypedEnvironment.class_intro;[exact (source_fact _ _ gc)|exact rank|].
   exact (ArithmeticTypingLocalConstructors.product G _ _ _ _ (depth v) (context v) X Y X d a va b vb c cv
     (normal_model _ _ model) (original_model _ _ model)
     (ArithmeticFusedBinderAssembly.at_sort G _ _ _ _ _ _ _ _ _ _ _ _ model dom) read
     (ArithmeticFusedBinderAssembly.at_sort G _ _ _ _ _ _ _ _ _ _ _ _ model ran) (source_fact _ _ ga) (source_fact _ _ gb)
     (source_fact _ _ gc) (source_fact _ _ mx) room).
Defined.
Definition domain_zero A a av bv X VX
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
    (arity v) (domain v) (depth v) (context v) (env v) A (sort a) X VX))
 (ga:derives G (grd (classifier s) a av)) (ranks:derives G (ArithmeticTypedProductGrades.bounds av bv one)):
 derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ current)) as specs.
 eapply ArithmeticTypedEnvironment.class_intro;[exact (source_fact _ _ ga)|apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ ranks)|].
 eapply ArithmeticFusedBinderAssembly.at_sort;[exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ specs))))|exact dom].
Defined.

(** [selection] is one witness of [source_classified], and [read] is one
    witness of [quote]. Their grade and quote code are the actual values. *)
Definition activate_selected seed g f A B u V arg X Y a va b vb c cv d H0 VX VY
 (paid:derives G (Le (charge O) (remaining v)))
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f (pi A B) u V))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))) (head:derives G (lambda u))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0))
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (arity v) (domain v) (depth v) (context v) (env v) A (sort a) X VX))
 (ran:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (Succ (arity v)) (ext (domain v) A) (Succ (depth v)) (ext (context v) X) (ArithmeticLiftedEnvironmentSyntax.lifted H0)
   B (sort b) Y VY))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) (pi A B)))
 (ta:derives G (ty (classifier s) (arity v) (domain v) A (sort a)))
 (tb:derives G (ty (classifier s) (Succ (arity v)) (ext (domain v) A) B (sort b)))
 (ga:derives G (grd (classifier s) a va)) (gb:derives G (grd (classifier s) b vb))
 (selection:derives G (ArithmeticTypedEnvironmentSyntax.class_point (classifier s) one (arity v) (domain v) (pi A B) c cv))
 (read:derives G (ArithmeticFusedBinderAssembly.read (interpretation s) (depth v) X d))
 (bx:derives G (Le X limit)) (by0:derives G (Le Y limit)):
 derives G (A.activated O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
   (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V one).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ selection)) as ts.
 pose proof (and_left _ _ _ selection) as gc.
 pose proof (and_left _ _ _ (and_right _ _ _ selection)) as rank.
 pose proof (R.facts ready R.Started) as start0.
 assert (mx:derives G (ArithmeticFusedBinderAssembly.maximum (classifier s) va vb cv)).
 { exact (source_maximum G (classifier s) (arity v) (domain v) A B a va b vb c cv ltac:(field start0)
     ta tb ga gb normal gc ts). }
 assert (bp:derives G (Le (pi X Y) (price s))).
 { eapply ArithmeticFusedBinderAssembly.node_bound;[exact bx|exact by0|].
   rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 assert (bs:derives G (Le (sort c) (price s))).
 { eapply transitive;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready (pi A B) (sort c) 3 ts)|].
   eapply transitive with (t:=limit);[apply ArithmeticAdditionCancellation.extend_right|].
   rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 pose proof (computed_product seed g f A B u V X Y a b d va vb c cv one H0 VX VY
    fn shift dom ran read ga gb gc mx rank (product_query _ _ _ _ _ ts bp bs)) as product.
 exact (activate seed g f (pi A B) u V arg X Y one paid fn nf head (and_left _ _ _ product) (and_right _ _ _ product)).
Defined.
End Frame.
Section Application.
Variables (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z)
 (mo:derives G (conditions O)) (width0:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s))).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation limit:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Definition application seed g f A B u V arg X Y a va b vb H0 VX VY
 (paid:derives G (Le (charge O) (remaining v)))
 (fn:derives G (ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
   (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g f (pi A B) u V))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))) (head:derives G (lambda u))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0))
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (arity v) (domain v) (depth v) (context v) (env v) A (sort a) X VX))
 (ran:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (Succ (arity v)) (ext (domain v) A) (Succ (depth v)) (ext (context v) X) (ArithmeticLiftedEnvironmentSyntax.lifted H0)
   B (sort b) Y VY))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) (pi A B)))
 (ta:derives G (ty (classifier s) (arity v) (domain v) A (sort a)))
 (tb:derives G (ty (classifier s) (Succ (arity v)) (ext (domain v) A) B (sort b)))
 (ga:derives G (grd (classifier s) a va)) (gb:derives G (grd (classifier s) b vb))
 (bx:derives G (Le X limit)) (by0:derives G (Le Y limit)):
 derives G (A.activated O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
   (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V one).
Proof.
 eapply (with_choices G (classifier s) (interpretation s) one (arity v) (domain v) (pi A B) (depth v) X).
 - exact (source_classified G O s v w Z ready seed g f (pi A B) u V arg fn nf head).
 - exact (quote G s v w Z ready X bx ltac:(field dom)).
 - intros J h move c cv d sel rd.
   pose proof (R.transport G J h s v w Z move ready) as ready'.
   pose proof (move _ mo) as mo';rewrite conditions_rename in mo'.
   pose proof (move _ width0) as width';cbn [rename_formula] in width';rewrite ArithmeticFusedZeroSelectionActions.old_ren in width'.
   rewrite A.activated_ren,source_ren,ArithmeticFusedCapturedPrefix.target_ren.
   eapply (activate_selected J (rename_parameters h O) (move_setup h s) (move_frame h v)
     (rename_term h w) (rename_term h Z) ready' mo' width'
     (rename_term h seed) (rename_term h g) (rename_term h f) (rename_term h A) (rename_term h B)
     (rename_term h u) (rename_term h V) (rename_term h arg) (rename_term h X) (rename_term h Y)
     (rename_term h a) (rename_term h va) (rename_term h b) (rename_term h vb) c cv d
     (rename_term h H0) (rename_term h VX) (rename_term h VY)).
   + pose proof (move _ paid) as p;exact p.
   + pose proof (move _ fn) as p;rewrite ArithmeticFusedMemoryResult.point_ren,source_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticBinaryConstructors.binary_rename in p;exact p.
   + pose proof (move _ nf) as p;rewrite ArithmeticFusedFutureBinderInputs.normal_ren,ArithmeticBinaryConstructors.binary_rename in p;exact p.
   + pose proof (move _ head) as p;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in p;exact p.
   + pose proof (move _ shift) as p;rewrite ArithmeticSupportedLiftResult.shifted_rename,interp_ren in p;exact p.
   + pose proof (move _ dom) as p;unfold ArithmeticFusedBinderAssembly.point in p;rewrite ArithmeticTypedReplacementSyntax.point_rename,ArithmeticArgumentPruning.unary_rename in p;rewrite <-class_ren,<-interp_ren;exact p.
   + pose proof (move _ ran) as p;unfold ArithmeticFusedBinderAssembly.point in p;rewrite ArithmeticTypedReplacementSyntax.point_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in p;rewrite <-class_ren,<-interp_ren;exact p.
   + pose proof (move _ normal) as p;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,class_ren in p;exact p.
   + pose proof (move _ ta) as p;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,class_ren in p;exact p.
   + pose proof (move _ tb) as p;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,class_ren in p;exact p.
   + pose proof (move _ ga) as p;unfold ArithmeticFusedBinderAssembly.grade in p;rewrite ArithmeticCheckerFacts.fact_rename in p;rewrite <-class_ren;exact p.
   + pose proof (move _ gb) as p;unfold ArithmeticFusedBinderAssembly.grade in p;rewrite ArithmeticCheckerFacts.fact_rename in p;rewrite <-class_ren;exact p.
   + rewrite class_ren,ArithmeticBinaryConstructors.binary_rename in sel;exact sel.
   + rewrite interp_ren in rd;exact rd.
   + pose proof (move _ bx) as p;cbn [rename_formula] in p;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in p;exact p.
   + pose proof (move _ by0) as p;cbn [rename_formula] in p;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in p;exact p.
Defined.
End Application.
End ArithmeticFusedMemoryActivation.
Print Assumptions ArithmeticFusedMemoryActivation.strict_credit.
Print Assumptions ArithmeticFusedMemoryActivation.funded.
Print Assumptions ArithmeticFusedMemoryActivation.activate.
Print Assumptions ArithmeticFusedMemoryActivation.computed_product.
Print Assumptions ArithmeticFusedMemoryActivation.activate_selected.
Print Assumptions ArithmeticFusedMemoryActivation.application.
