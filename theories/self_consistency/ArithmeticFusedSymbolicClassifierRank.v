(** At an actual ranked beta sweep, charge the post-pass operand to the
    caller and substitute it into the independently observed open classifier.
    The classifier uses one fewer parallel round than the caller. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult
 ArithmeticRankedSubstitutionSupply ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampPrefixSupply ArithmeticRankStampWitness ArithmeticSelectedStampProgram ArithmeticUniformSweepBetaSource
 ArithmeticUniformStampObservers ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup
 ArithmeticProjectedRawInput ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicClassifierStamp
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicClassifierRank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation marks:=ArithmeticSelectedStampWitness.ranks.
Local Abbreviation sels:=ArithmeticSelectedStampWitness.selections. Local Abbreviation cap:=ArithmeticRankStampWitness.carrier.
Local Abbreviation storage:=ArithmeticSelectedStampStorage.size. Local Abbreviation marked:=ArithmeticFusedSymbolicClassifierStamp.marked.
Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation rm:=ArithmeticRankedRedexProgram.model.
Local Abbreviation entry:=ArithmeticRankedRedexProgram.fact. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Local Ltac lifted m x law:=let v:=fresh in pose proof (m _ x) as v;rewrite law in v;exact v.
Definition slots X (p s r:fs) d B l h new W R C T j:=match j with
 |0=>cap(obs X)|1=>marks X|2|21=>syntax_table(obs X)|3=>Succ(syntax_bound(obs X))|6=>T|7=>C
 |9|27=>d|10=>s 7|11=>r 7|12=>r 8|13=>W|14=>R|17=>r 6|18=>storage(obs X)|19=>sels X
 |20=>syntax_bound(obs X)|22=>rk p|23=>p 4|24=>p 3|25=>Succ(p 1)|26|35=>s 1|29=>Succ(s 1)
 |30=>B|31=>l|33=>h|36=>new|_=>Zero end.

Record ranked G d n t:=Ranked { syntax:term; original:term; region:term; table:term; label:term; flag:term;
  syntax_model:derives G (mod syntax original); rank_model:derives G (rm region original (Succ syntax)table);
  classifier:derives G (entry table region d n t label Zero flag) }.
Definition realize G (q:fs) P Z (S0:ArithmeticRankedSubstitutionSupply.source G q P)
 (M:derives G (mod (q 7)(q 6)))(g:q 32=Zero)
 (go:forall J f,mv G J f->ranked J (rn f(q 9))(rn f(q 35))(rn f(q 36))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticRankedSubstitutionSupply.fresh G q P);[exact S0|];intros J f V m rel post.
 pose (src:=act f q);pose (cfg:=ArithmeticRankedSubstitutionBudget.table src (src 22) V).
 eapply (ArithmeticRankedSubstitutionResult.open_output J cfg (src 35)(src 36)(src 32)(src 33));[exact post|].
 intros I h l e mh pack;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mh _ (m _ M)) as mr;rewrite !model_rename in mr.
 pose proof (mh _ rel) as graph;unfold ArithmeticRankedSubstitutionBudget.graph in graph;rewrite ArithmeticRankedRedexProgram.model_rename in graph.
 pose proof (and_left _ _ _ (and_right _ _ _ pack)) as stamp.
 eapply (go I (fun j=>h(f j))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)).
 unfold src,act,cfg,ArithmeticRankedSubstitutionBudget.table in stamp;cbn beta iota zeta in stamp.
 rewrite g in stamp;rewrite !rename_term_comp in stamp,mr;unfold src,act in graph;rewrite !rename_term_comp in graph.
 cbn [rename_term] in graph;rewrite !rename_term_comp in graph.
 unfold src,act in stamp;rewrite ?rename_term_comp in stamp;exact (Ranked _ _ _ _ _ _ _ _ l e mr graph stamp).
Qed.

Definition family_at G X D A B i l h p s r old d P old_classifier new Z
 (M:derives G (ready X))(site:frame G p old s d r P)
 (mb:derives G (marked X (s 1)D A B i l h))(domain:derives G (Eq i (s 7)))
 (run:advance G (s 1)B (r 6)old_classifier new)
 (go:forall J f W R C T F,mv G J f->
   ArithmeticRankedSubstitutionSupply.source J (act f (slots X p s r d B l h new W R C T)) F->
   derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct run as [W R mw operation C0 T0 H0 orig0 super0 edge so sn].
 destruct sn as [C [T [mt sc]]].
 pose proof (and_left _ _ _ (ArithmeticUniformSweepBetaSource.prices G p old s d r P site)) as paid.
 pose proof (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ site) as obs0.
 pose proof (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ site) as operand_scope.
 pose proof (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ site) as operand.
 assert (source_model:derives G (mod (p 1)(p 3))) by field obs0.
 assert (arg_model:derives G (rm (rk p)(p 3)(Succ(p 1))(p 4))) by field obs0.
 assert (arg:derives G (entry (p 4)(rk p)d (s 1)(r 6)(r 7)(s 7)(r 8))) by (eapply and_left;eapply and_left;exact operand).
 assert (body_model:derives G (ArithmeticRankStampWitness.graph (obs X)(marks X))) by field M.
 assert (body:derives G (ArithmeticRankStampWitness.entry (obs X)(marks X)(Succ(s 1))B l Zero h)) by (eapply and_left;eapply and_right;eapply and_left;eapply and_left;exact mb).
 assert (sm:derives G (ArithmeticSelectedStampProgram.model (storage(obs X))(syntax_table(obs X))(Succ(syntax_bound(obs X)))(sels X))) by exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 assert (p0:derives G (mod (syntax_bound(obs X))(syntax_table(obs X)))) by (apply original_model;field M).
 assert (occ:derives G (ArithmeticSelectedStampProgram.selected (sels X)(storage(obs X))(Succ(s 1))Zero B l (s 7))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_right;exact mb];repeat first [split|apply eq_reflexivity|exact domain|exact tt]. }
 pose (q:=slots X p s r d B l h new W R C T).
 eapply (ArithmeticSelectedStampPrefixSupply.offset G (Add (cap(obs X))(p 1)) Zero);intros J f F m room _ MF.
 pose (K:=ArithmeticTypingOffsetParameters.substitutions F).
 pose (K0:=ArithmeticTypingOffsetModels.substitution_conditions J F MF).
 pose proof (ArithmeticTypingOffsetModels.source_input_bound J F MF) as fits;rewrite room in fits;cbn [rename_term] in fits.
 eapply (go J f W R C T K m);constructor.
 - exact K0.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fits].
 - eapply (ArithmeticModelCarrier.original_fact J (rn f(p 1)) _ (rn f(p 3)));[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fits]|lifted m source_model model_rename|apply ArithmeticOffsetSubstitutionSetup.source_model;exact K0|lifted m operand_scope fact_rename].
 - lifted m arg_model ArithmeticRankedRedexProgram.model_rename.
 - lifted m arg ArithmeticRankedRedexProgram.fact_rename.
 - apply reflexive.
 - apply imp_intro,under;exact (m _ paid).
 - unfold ArithmeticRankStampWitness.graph in body_model;lifted m body_model ArithmeticRankedRedexProgram.model_rename.
 - unfold ArithmeticRankStampWitness.entry in body;lifted m body ArithmeticRankedRedexProgram.fact_rename.
 - apply zero.
 - lifted m sm ArithmeticSelectedStampProgram.model_rename.
 - lifted m p0 model_rename.
 - lifted m occ ArithmeticSelectedStampProgram.selected_rename.
 - lifted m mw model_rename.
 - unfold ArithmeticGuardedSubstitutionSweep.raw in operation;lifted m operation fact_rename.
 - lifted m mt model_rename.
 - lifted m sc fact_rename.
Defined.

Theorem at_firing G X D A B i l h p s r old d P old_classifier new Z
 (M:derives G (ready X))(site:frame G p old s d r P)
 (mb:derives G (marked X (s 1)D A B i l h))(domain:derives G (Eq i (s 7)))
 (run:advance G (s 1)B (r 6)old_classifier new)
 (go:forall J f,mv G J f->ranked J (rn f d)(rn f(s 1))(rn f new)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (family_at G X D A B i l h p s r old d P old_classifier new Z M site mb domain run).
 intros J f W R C T F m source.
 pose (q:=act f (slots X p s r d B l h new W R C T)).
 eapply (realize J q F);[exact source|exact (ArithmeticRankedSubstitutionSupply.scope_model _ _ _ source)|reflexivity|].
 intros I g mg row;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   change (ranked I (rn g(rn f d))(rn g(rn f(s 1)))(rn g(rn f new))) in row;rewrite !rename_term_comp in row.
   exact (go I (fun j=>g(f j))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)row).
Qed.
End ArithmeticFusedSymbolicClassifierRank.
Print Assumptions ArithmeticFusedSymbolicClassifierRank.at_firing.
