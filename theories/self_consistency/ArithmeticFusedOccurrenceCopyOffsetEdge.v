(** A bounded query edge for a genuine de Bruijn offset. Both observer
    bounds are calculated from the fixed rank observer. Every admitted
    edge can be read back in the least models at those bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFiniteSetActions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticHornModelSubstitution ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformRankedNodes ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyOffsetComparison ArithmeticFusedOccurrenceCopyRankScope
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyOffsetEdge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Definition base(p:fs):=Add(ArithmeticScopeCarrier.scope_limit(rank p))(p 1).
Definition size p:=ArithmeticOffsetShiftEnvelopes.limit(base p).
Definition cap p:=ArithmeticFiniteSetActions.capacity(Succ(size p)).
Definition observe p k a t u R U:=Imp(And(rm(size p)R(Succ(size p)))(om(size p)R(Succ(size p))U(Succ(size p))))(off U(Succ(size p))k a t u).
Definition edge p k a t u:=alls 2(cap p)(observe(ren(fun i=>2+i)p)(up 2 k)(up 2 a)(up 2 t)(up 2 u)(Var 1)(Var 0)).
Lemma size_ren p f:rn f(size p)=size(ren f p).
Proof. unfold size,base;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma size_sub p f:st f(size p)=size(sub f p).
Proof. unfold size,base;rewrite ArithmeticOffsetShiftEnvelopes.limit_subst;cbn [subst_term];rewrite ArithmeticScopeCarrier.scope_limit_subst,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma size_ext p q(H:forall i,p i=q i):size p=size q.
Proof. unfold size,base,rank;repeat rewrite H;reflexivity. Qed.
Lemma observe_ext p q k a t u R U(H:forall i,p i=q i):observe p k a t u R U=observe q k a t u R U.
Proof. unfold observe;rewrite(size_ext p q H);reflexivity. Qed.
Lemma observe_ren p k a t u R U f:rename_formula f(observe p k a t u R U)=observe(ren f p)(rn f k)(rn f a)(rn f t)(rn f u)(rn f R)(rn f U).
Proof. unfold observe;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticOffsetShiftProgram.model_rename,ArithmeticOffsetShiftProgram.fact_rename;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Lemma observe_sub p k a t u R U f:subst_formula f(observe p k a t u R U)=observe(sub f p)(st f k)(st f a)(st f t)(st f u)(st f R)(st f U).
Proof. unfold observe;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOffsetShiftProgram.model_subst,ArithmeticOffsetShiftProgram.fact_subst;cbn [subst_term];rewrite size_sub;reflexivity. Qed.
Lemma edge_ren p k a t u f:rename_formula f(edge p k a t u)=edge(ren f p)(rn f k)(rn f a)(rn f t)(rn f u).
Proof. unfold edge,cap,ArithmeticFiniteSetActions.capacity;rewrite all_block_rename,observe_ren,!up_rename;cbn [rename_term];rewrite size_ren;f_equal;apply observe_ext;intro i;apply up_rename. Qed.
Lemma edge_sub p k a t u f:subst_formula f(edge p k a t u)=edge(sub f p)(st f k)(st f a)(st f t)(st f u).
Proof. unfold edge,cap,ArithmeticFiniteSetActions.capacity;rewrite block_subst,observe_sub,!lifted_up;cbn [subst_term];rewrite size_sub;f_equal;apply observe_ext;intro i;apply lifted_up. Qed.
Lemma edge_ext p q k a t u(H:forall i,p i=q i):edge p k a t u=edge q k a t u.
Proof. unfold edge,cap;rewrite(size_ext p q H);f_equal;apply observe_ext;intro i;unfold ren;rewrite H;reflexivity. Qed.
Lemma bounded_edge p k a t u:bounded(edge p k a t u).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply ArithmeticOffsetShiftProgram.model_bounded]|apply ArithmeticOffsetShiftProgram.fact_bounded]. Qed.
Theorem read G p k a t u R U(B:derives G(Le R(cap p)))(C:derives G(Le U(cap p)))
 (M:derives G(rm(size p)R(Succ(size p))))(N:derives G(om(size p)R(Succ(size p))U(Succ(size p))))(E:derives G(edge p k a t u)):
 derives G(off U(Succ(size p))k a t u).
Proof. pose(s:=fun j=>nth j[U;R]Zero);pose proof(assigned 2 G(cap p)_ s ltac:(intros [|[|i]] h;first[exact B|exact C|lia]) E)as h.
 rewrite observe_sub,!assign_up,(observe_ext _ p _ _ _ _ _ _ (fun j=>assign_up 2 s(p j))) in h;eapply imp_elim;[exact h|apply and_intro;assumption]. Qed.
Theorem observed G p W Y U n k a t u d l g h
 (M:derives G(models p))(D:derives G(ent(pars p)d n t l g h))(WR:derives G(rm W Y(Succ W)))(WT:derives G(om W Y(Succ W)U(Succ W)))
 (amount:derives G(Le a(rank p)))(depth:derives G(Le k n))(L:derives G(off U(Succ W)k a t u)):derives G(edge p k a t u).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(base p)(Succ(base p)))|].
 match goal with |-derives (?B::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G B);pose(bm:=and_right _ _ _ (here K B))end.
 unfold shift_formula;rewrite edge_ren;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?B::?K) _=>pose(f:=fun i=>2+i);match type of bm with derives ?J _=>pose(v:=ArithmeticSourceModelWitnesses.under_block 2 J (cap(ren S p)) B)end;pose proof(and_left _ _ _ (here K B))as raw;pose proof(and_right _ _ _ (here K B))as rel end.
 pose(mv:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ m v);pose(F:=fun i=>f(S i));pose(P:=ren F p).
 pose proof(v _ bm)as base0;rewrite ArithmeticCheckerFacts.model_rename in base0.
 pose proof(mv _ M)as obs;rewrite ArithmeticUniformStampObservers.models_ren in obs.
 pose proof(mv _ D)as src;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in src.
 pose proof(mv _ WR)as old;rewrite ArithmeticCheckerFacts.model_rename in old.
 pose proof(mv _ WT)as old0;rewrite ArithmeticOffsetShiftProgram.model_rename in old0.
 pose proof(mv _ L)as fact;rewrite ArithmeticOffsetShiftProgram.fact_rename in fact.
 assert (bx:rn f(shift_term(base p))=base P) by(unfold shift_term;rewrite rename_term_comp;unfold base;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity).
 match type of base0 with derives ?K _=>change(derives K(rm(rn f(shift_term(base p)))(Var 2)(Succ(rn f(shift_term(base p))))))in base0 end;rewrite bx in base0.
 match type of base0 with derives ?K _=>assert (ss:derives K(ArithmeticCheckerFacts.fact(Var 2)(Succ(base P))Scope[rn F n;rn F t]))end.
 { eapply ArithmeticFusedOccurrenceCopyRankScope.collect;[exact obs|exact base0|apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right|exact src]. }
 assert (sx:size(ren f(ren S p))=size P) by(apply size_ext;intro i;unfold ren,P,F;apply rename_term_comp).
 match type of ss with derives ?K0 _=>change(derives K0 (off(Var 0)(Succ(size(ren f(ren S p))))(rn f(rn S k))(rn f(rn S a))(rn f(rn S t))(rn f(rn S u))))end;rewrite sx,!rename_term_comp.
 match type of ss with derives ?K0 _=>change(derives K0 (rm(size(ren f(ren S p)))(Var 1)(Succ(size(ren f(ren S p))))))in raw end;rewrite sx in raw.
 match type of ss with derives ?K0 _=>change(derives K0 (om(size(ren f(ren S p)))(Var 1)(Succ(size(ren f(ren S p))))(Var 0)(Succ(size(ren f(ren S p))))))in rel end;rewrite sx in rel.
 eapply ArithmeticFusedOccurrenceCopyOffsetComparison.compact;[exact base0|exact old|exact old0|exact raw|exact rel|apply reflexive| |exact(mv _ depth)|exact ss|exact fact].
 eapply transitive;[|eapply ArithmeticScopeCarrier.carrier_bound;apply ArithmeticAdditionCancellation.extend_right];pose proof(mv _ amount)as b;cbn [rename_formula] in b;rewrite ArithmeticUniformStampObservers.rank_ren in b;exact b.
Qed.
End ArithmeticFusedOccurrenceCopyOffsetEdge.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetEdge.observed.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetEdge.read.
