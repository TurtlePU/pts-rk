(** Allocate the residual observer once from the original readback table.
    The output read has the original normal value and a smaller or equal
    script, even when the developed input contains new redexes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackCases ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder
 ArithmeticFusedSymbolicHeadStore ArithmeticWorkerBodyParallelProgram ArithmeticReadbackFunctionSyntax ArithmeticReadbackScopes
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticProjectedRawInput ArithmeticAdditionOrder
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticSourceStageSelection
 ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticClauseRenaming ArithmeticFormulaActions.
Module ArithmeticDevelopedReadbackSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticDevelopedReadback.ArithmeticDevelopedReadback.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation mod W R:=(ArithmeticCheckerFacts.model W R (Succ W)).
Local Abbreviation sup:=ArithmeticSuperdevelopment.model. Local Abbreviation opt:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation size:=ArithmeticReadbackScopeBounds.limit.
Definition reading P b n t d u:=ArithmeticNormalizedFacts.fact (normal_table P)(Succ(normal_bound P))
 (ArithmeticReadbackFunctionSyntax.op b)[n;t;d;u].
Lemma reading_ren P b n t d u f:rename_formula f(reading P b n t d u)=
 reading (rename_parameters f P)b(rn f n)(rn f t)(rn f d)(rn f u).
Proof. unfold reading;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition slots (v:nat->term) P Q (i:nat):=match i with
 |0|1|2|3|4|5=>v i|6=>syntax_bound P|7=>syntax_table P|8=>normal_bound P|9=>normal_table P|
 10=>syntax_bound Q|11=>syntax_table Q|12=>normal_bound Q|_=>normal_table Q end.
Definition budget (v:nat->term) P:=let x:=Add (normal_bound P)(v 0) in
 ArithmeticFusedZeroSelection.sum [syntax_bound P;normal_bound P;v 1;v 2;size (syntax_bound P)(normal_bound P);
   query_at true x;query_at false x].
Definition allocate G v P Z (M:derives G(conditions P))(store0:derives G(ArithmeticFusedSymbolicHeadStore.ready(Add(normal_bound P)(normal_bound P))v))
 (go:forall J f Q,mv G J f->derives J(conditions Q)->models J (slots(ren f v)(rename_parameters f P)Q)->
   derives J(Le(size (rn f(syntax_bound P))(rn f(normal_bound P)))(syntax_bound Q))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (B:=budget v P);eapply (ArithmeticSourceModelWitnesses.with_model G B);intros J f R N T A m _ _ _ _ mq.
 pose (Q:=ArithmeticTypedModelSyntax.instance (rn f B)R N T A);pose (Y:=rename_parameters f P);pose (p:=slots(ren f v)Y Q).
 pose proof(m _ M) as mp;rewrite conditions_rename in mp.
 assert (sr:derives J(Le(rn f B)(syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (nr:derives J(Le(rn f B)(normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert (sc:derives G(Le(size(syntax_bound P)(normal_bound P))B)) by (unfold B,budget;ArithmeticFusedZeroSelection.pick).
 pose proof(m _ sc) as cap;cbn [rename_formula] in cap;rewrite ArithmeticReadbackScopeBounds.limit_rename in cap.
 eapply (go J f Q m mq);[|eapply transitive;[exact cap|exact sr]].
 constructor.
 - pose proof(m _ store0) as s;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in s;exact s.
 - exact (original_model _ _ mp).
 - exact (normal_model _ _ mp).
 - exact (original_model _ _ mq).
 - exact (normal_model _ _ mq).
 - eapply transitive;[|exact sr];apply (m (Le (syntax_bound P) B));unfold B,budget;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[|exact nr];apply (m (Le (normal_bound P) B));unfold B,budget;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[|exact sr];apply (m (Le (v 1) B));unfold B,budget;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[|exact nr];apply (m (Le (v 2) B));unfold B,budget;ArithmeticFusedZeroSelection.pick.
 - intro b;assert (price:derives G(Le(query_at b(Add(normal_bound P)(v 0)))B)) by
     (destruct b;unfold B,budget;ArithmeticFusedZeroSelection.pick).
   eapply transitive;[|exact nr];pose proof(m _ price) as price1;cbn [rename_formula] in price1;unfold query_at,ArithmeticNormalizedProgram.query in price1;
   rewrite ArithmeticCallSyntax.invoke_rename in price1;exact price1.
Defined.
Definition final G P b n u d y Z:=forall J f Q c,mv G J f->derives J(conditions Q)->derives J(inc(rename_parameters f P)Q)->
 derives J(Le c(rn f d))->derives J(reading Q b (rn f n)(rn f y)c(rn f u))->derives J(rename_formula f Z).
Definition carry G P b n u d y Z J f (m:mv G J f)(use:final G P b n u d y Z):
 final J (rename_parameters f P)b(rn f n)(rn f u)(rn f d)(rn f y)(rename_formula f Z).
Proof.
 intros K g Q c mg mq incl pay rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in incl;repeat rewrite rename_term_comp in pay;repeat rewrite rename_term_comp in rd.
 exact(use K (fun i=>g(f i))Q c (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)mq incl pay rd).
Defined.
Definition at_models G p P Q b n t u d y V W R H Z (M:models G (slots p P Q))
 (source:derives G(conditions P))(target:derives G(conditions Q))
 (cap:derives G(Le(size(syntax_bound P)(normal_bound P))(syntax_bound Q)))
 (read:derives G(reading P b n t d u))(raw:derives G(mod W R))(super:derives G(sup V R(Succ W)H))
 (dev:derives G(opt V H n t y))(use:final G P b n u d y Z):derives G Z.
Proof.
 pose (s:=slots p P Q).
 assert (scope:ArithmeticProjectedRawInput.scoped G n t).
 { exists (syntax_bound Q),(syntax_table Q);split;[exact (original_model _ _ target)|].
   eapply (ArithmeticReadbackScopes.scoped G (ArithmeticReadbackScopeSyntax.read_kind b) false (normal_bound P)(syntax_bound P)
    (syntax_bound Q)(syntax_table P)(normal_table P)(syntax_table Q) n t d u cap (original_model _ _ source)(original_model _ _ target)(normal_model _ _ source)).
   rewrite ArithmeticReadbackScopeSyntax.read_operation;exact read. }
 assert (resident:derives G(edge s n t y)).
 { eapply or_elim;[exact dev|apply or_left,here|apply or_right].
   eapply (ArithmeticFusedSymbolicHeadStore.restrict _ (Add(normal_bound P)(normal_bound P))s V W R H n t y);
    [apply under;exact(store M)|apply under;exact raw|apply under;exact super|apply under,ArithmeticAdditionOrder.monotone|
     destruct scope as [C [T [mt st]]];exists C,T;split;apply under;assumption|apply here].
   - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 0 read).
   - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 1 read). }
 assert (incl:derives G(inc P Q)) by (apply and_intro;[apply ArithmeticTypedSourceTransfer.joint,source|apply and_intro;
    [apply ArithmeticTypedSourceTransfer.joint,target|apply and_intro;[exact(source_width _ _ M)|exact(source_range _ _ M)]]]).
 eapply open_result;[exact (ArithmeticDevelopedReadbackCases.forward G s b n t d u y M read resident)|].
 intros J f c m fee out;pose proof(m _ target) as mq;rewrite conditions_rename in mq.
 pose proof(m _ incl) as include0;rewrite ArithmeticTypedSourceTransfer.includes_rename in include0.
 exact(use J f (rename_parameters f Q)c m mq include0 fee out).
Defined.
Theorem forward G P b n t d u y V W R H Z (M:derives G(conditions P))(read:derives G(reading P b n t d u))
 (raw:derives G(mod W R))(su:derives G(sup V R(Succ W)H))(dev:derives G(opt V H n t y))(use:final G P b n u d y Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicHeadStore.fresh G (Add(normal_bound P)(normal_bound P)));intros J f p m store0.
 pose proof(m _ M) as mp;rewrite conditions_rename in mp.
 eapply (allocate J p (rename_parameters f P) _ mp store0);intros K g Q mg mq ready0 cap.
 pose (fg:=fun i=>g(f i));pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 pose proof(both _ raw) as mr;rewrite ArithmeticCheckerFacts.model_rename in mr.
 pose proof(both _ su) as supr;rewrite ArithmeticSuperdevelopment.model_rename in supr.
 pose proof(both _ dev) as e;rewrite ArithmeticSuperdevelopmentBinder.observed_rename in e.
 pose proof(mg _ (m _ read)) as r;rewrite !reading_ren in r.
 pose proof(mg _ mp) as mm;rewrite conditions_rename in mm.
 eapply (at_models K (ren g p)(rename_parameters g(rename_parameters f P))Q b _ _ _ _ (rn g(rn f y)) _ _ _ _ _ ready0 mm mq cap r mr supr).
 - rewrite !rename_term_comp;exact e.
 - exact (carry _ _ _ _ _ _ _ _ _ _ mg (carry _ _ _ _ _ _ _ _ _ _ m use)).
Qed.
End ArithmeticDevelopedReadbackSupply.
Print Assumptions ArithmeticDevelopedReadbackSupply.forward.
