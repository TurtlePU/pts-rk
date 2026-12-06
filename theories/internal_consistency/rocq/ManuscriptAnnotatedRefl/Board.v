(** Source scope, compact erasures and product assembly are allocated once. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRefl Require State.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptShiftOlder Require Source.
From ManuscriptErasureLifting Require Donor.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptDeletionSeed Require SeedRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six W R H:=(TypingProgram.model W R(Succ W)H).
Definition cells q tags S R H P K i:=nth i[it 256 q;Storage.ceiling q;tags;it 768 q;H;R;it 1536 q;P;K;S]Zero.
Lemma scope_fee G q:le G(Source.width q)(it 256 q).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Source.width(Var 0)) G(fun _=>q)q(fun _=>reflexive G q))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma tag_fee G q:le G(Storage.ceiling q)(it 256 q).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G(fun _=>q)q(fun _=>reflexive G q))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma double G h k q (fit:h+3<=k):le G(Add(it h q)(it h q))(it k q).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.sum_bound;apply reflexive|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Theorem frame G q tags S R H P K (T:derives G(SubjectTags.model(Storage.ceiling q)tags))
 (scope:derives G(raw(it 256 q)S))(sm:derives G(raw(it 768 q)R))(s6:derives G(six(it 768 q)R H))
 (bg:derives G(raw(it 1536 q)P))(b6:derives G(six(it 1536 q)P K)):
 derives G(State.frame(cells q tags S R H P K)).
Proof.
 unfold State.frame,State.seed,SeedRows.funded,SeedRows.base,cells;cbn[nth].
 repeat apply and_intro;try assumption.
 - unfold SeedRows.capacity,Workspace.price. change (le G(it 512(Add(it 768 q)(it 768 q)))(it 1536 q)).
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(double G 768 772 q ltac:(lia))|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply tag_fee.
 - eapply transitive;[apply Donor.width_height|]. eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(double G 256 260 q ltac:(lia))|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Definition bank G q k R H:=StageAllocation.group G q k R 1 (fun _=>k) H.
Theorem allocate G q tags Z (T:derives G(SubjectTags.model(Storage.ceiling q)tags))
 (use:forall J f,mv G J f->forall S R H P K,derives J(State.frame(cells(rn f q)(rn f tags)S R H P K))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(StageAllocation.open_at G q 256 1 (fun _=>256));intros I f m S H0 first.
 eapply(StageAllocation.open_at I (rn f q) 768 1 (fun _=>768));intros J g v R H second.
 eapply(StageAllocation.open_at J (rn g(rn f q)) 1536 1 (fun _=>1536));intros L k u P K third.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(use L _ (Supply.join _ _ _ _ _ (Supply.join _ _ _ _ _ m v)u) (rn k(rn g S))(rn k R)(rn k(H 0))P(K 0)).
 eapply frame.
 - pose proof(u _ (v _ (m _ T)))as tg;rewrite !ArithmeticDomainSyntax.rename_formula_comp,TagInductionRules.model_ren in tg;exact tg.
 - pose proof(u _ (v _ (StageModels.raw_model _ _ _ _ _ _ first)))as s;rewrite ArithmeticDomainSyntax.rename_formula_comp,model_rename in s.
   cbn[rename_term]in s;rewrite !ArithmeticTermTowerBounds.iterate_rename in s;rewrite ?ArithmeticEquality.rename_term_comp in s |- *;exact s.
 - pose proof(u _ (StageModels.raw_model _ _ _ _ _ _ second))as r;rewrite model_rename in r;cbn[rename_term]in r;rewrite !ArithmeticTermTowerBounds.iterate_rename in r;rewrite <-(ArithmeticEquality.rename_term_comp q (fun i=>k(g i)) f),<-(ArithmeticEquality.rename_term_comp (rn f q) k g);exact r.
 - pose proof(snd(StageModels.members _ _ _ _ _ _ second 0 ltac:(lia)))as old;change(derives J(six(it 768(rn g(rn f q)))R(H 0)))in old;pose proof(u _ old)as h;rewrite TypingViews.model_ren in h;cbn[rename_term]in h;unfold StageAllocation.widths in h;rewrite !ArithmeticTermTowerBounds.iterate_rename in h;rewrite <-(ArithmeticEquality.rename_term_comp q (fun i=>k(g i)) f),<-(ArithmeticEquality.rename_term_comp (rn f q) k g);exact h.
 - rewrite <-(ArithmeticEquality.rename_term_comp q (fun i=>k(g i)) f),<-(ArithmeticEquality.rename_term_comp (rn f q) k g);exact(StageModels.raw_model _ _ _ _ _ _ third).
 - rewrite <-(ArithmeticEquality.rename_term_comp q (fun i=>k(g i)) f),<-(ArithmeticEquality.rename_term_comp (rn f q) k g);exact(snd(StageModels.members _ _ _ _ _ _ third 0 ltac:(lia))).
Qed.
Print Assumptions allocate.
