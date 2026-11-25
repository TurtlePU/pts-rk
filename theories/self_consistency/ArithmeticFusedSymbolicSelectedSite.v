(** Grade alignment for an actual copied variable-headed application at
    the first exposed beta site. The same copy supplies both children,
    and the same lifted pass supplies the named returned function. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage
 ArithmeticLiftedPassRows ArithmeticLiftedPassProgram ArithmeticLiftedPassFunctionality ArithmeticLiftedPassConstructors ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix
 ArithmeticOriginalApplicationOccurrences ArithmeticOffsetShiftProgram ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicZeroSweep
 ArithmeticFusedSymbolicZeroSweepSyntax ArithmeticFusedSymbolicApplicationGrade ArithmeticFusedSymbolicSelectedAlignment ArithmeticOffsetGradeRecovery
 ArithmeticRankStampShiftSupply ArithmeticRankedSubstitutionModels ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticUniformContractumSupply ArithmeticOffsetSubstitutionSetup.
Module ArithmeticFusedSymbolicSelectedSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation pass:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation rank_model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation fixed:=ArithmeticFusedSymbolicZeroSweepSyntax.same. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation row:=ArithmeticUniformSweepSite.site. Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation frm:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation offset:=ArithmeticOffsetShiftProgram.fact.
Local Abbreviation offset_table:=ArithmeticOffsetShiftProgram.model. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation scoped W R n t:=(ArithmeticCheckerFacts.fact R (Succ W) Scope [n;t]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition offset_fixed G p q n t l g h N y u a W R O Y Z k delta
 (mt:derives G (rank_model p))(old:derives G (rank p Zero n t l g h))(mq:derives G (tables q))
 (step:derives G (pass q N y l u a))(mr:derives G (raw W R (Succ W)))(sc:derives G (scoped W R N y))
 (mo:derives G (offset_table O Y (Succ O) Z (Succ O)))(shift:derives G (offset Z (Succ O) k delta t y)):
 derives G (fixed y l u a).
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (ArithmeticRankStampShiftSupply.size (p 0) W) R (Succ W))|].
 match goal with |-derives (?F::?D) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose (J:=F::D) end.
 pose proof (mv _ mt) as mm;unfold rank_model in mm;rewrite ArithmeticRankedRedexProgram.model_rename in mm.
 pose proof (mv _ old) as oo;unfold rank in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose proof (mv _ mq) as qq;unfold tables in qq;rewrite ArithmeticLiftedPassProgram.model_ren in qq.
 pose proof (mv _ step) as edge;rewrite ArithmeticLiftedPassFunctionality.seen_ren in edge.
 pose proof (mv _ mr) as rm;rewrite ArithmeticCheckerFacts.model_rename in rm.
 pose proof (mv _ sc) as cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 pose proof (mv _ mo) as om;rewrite ArithmeticOffsetShiftProgram.model_rename in om.
 pose proof (mv _ shift) as off;rewrite ArithmeticOffsetShiftProgram.fact_rename in off.
 pose (V:=ArithmeticRankStampShiftSupply.size (shift_term(p 0))(shift_term W)).
 assert (vm:derives J (ArithmeticRankedRedexProgram.model V (shift_term R)(Succ(shift_term W))(Var 0)))
 by (unfold V,shift_term;rewrite <-ArithmeticRankStampShiftSupply.size_rename;eapply and_right;apply here).
 eapply (ArithmeticFusedSymbolicZeroSweep.fixed J (ArithmeticOffsetGradeRecovery.table V (Var 0)(shift_term R)(Succ (shift_term W)))(rs S q)
 (shift_term N)(shift_term y)(shift_term l)(shift_term g)(shift_term h)(shift_term N)(shift_term u)(shift_term a));[exact vm| |exact qq|exact edge].
 eapply (ArithmeticRankedSubstitutionModels.offset J);[exact mm|exact oo|exact rm|exact vm|apply ArithmeticOrderDeductions.reflexive|exact om|exact off|exact cc].
Qed.
Section Call.
Context (G:list formula)(X:settings)(a p q s r cb original:fs)
 (k E c t F body U V l h z flag d:term)(old:bool)(A:ArithmeticRankedOccurrenceInduction.motive)(P:ArithmeticOffsetSubstitutionSetup.parameters)
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(copies:derives G (cm cb))
 (origin:derives G (ArithmeticLambdaCallOrigin.origin X a body U V l h z flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(a 0))(ArithmeticFreshProductGrades.ctx a) k E))
 (application:derives G (orig X (Add (Succ(a 0)) k) E (var c) t F original))
 (site:row G (deco A) p q d (op old) s (r 9))(step:derives G (call (deco A) p d old s r))
 (work:frm G p old s d r P).
Let mark:=bind (a 5)(a 7) l z.
Definition copied repl:=move cb k repl mark (app (var c)t)(stamp (original 5)(original 10)(original 12))(app (s 2)(s 3))(stamp (s 10)(s 4)(s 5)).
Let fp:=box p.
Let P0:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ work.
Let seen:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ step).
Let mt:derives G (rank_model (src X)):=ltac:(unfold src,rank_model;get M).
Let mp:derives G (rank_model (pars p)):=ltac:(get P0).
Let mq:derives G (tables fp):=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site)))).
Let pre:derives G (rank (src X) Zero (a 0)(lam (a 2) body) mark (a 5)(Succ Zero)):=ltac:(eapply and_left;eapply and_right;eapply and_left;eapply and_left;eapply and_right;exact origin).
Let returned:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ work.
Definition scores repl (start:derives G (copied repl)):=ArithmeticFusedSymbolicApplicationGrade.first G X a p s r cb fp (s 1) old k E c t F body U V l h z flag original repl mark M copies mq origin prefix application start seen mp (snd (ArithmeticUniformSweepSite.checked site)).
Definition pass_on repl (start:derives G (copied repl)):derives G (pass fp (s 1) repl mark (lam (r 2)(r 3))(r 4)).
Proof. pose (H:=and_right _ _ _ (and_right _ _ _ (scores repl start)));eapply ArithmeticFactTransport.transport;[|exact seen];repeat first [split|exact tt|apply eq_reflexivity|get H]. Defined.
Definition splice repl (start:derives G (copied repl))(grades:derives G (And (Eq (a 7)(r 14))(Eq (a 9)(r 13)))):derives G (align s r).
Proof. pose (R:=scores repl start);apply and_intro;[exact (transitivity _ _ _ _ (and_left _ _ _ R)(and_left _ _ _ grades))|
 exact (transitivity _ _ _ _ (and_left _ _ _ (and_right _ _ _ R))(and_right _ _ _ grades))]. Defined.
Definition direct (start:derives G (copied (lam (a 2) body))):derives G (align s r).
Proof.
 pose (ident:=ArithmeticFusedSymbolicZeroSweep.fixed G (src X) fp (a 0)(lam (a 2) body) mark (a 5)(Succ Zero)(s 1)(lam (r 2)(r 3))(r 4) mt pre mq (pass_on _ start)).
 eapply (splice _ start);eapply (ArithmeticFusedSymbolicSelectedAlignment.direct G X p (a 0)(a 1)(a 2) body (a 5)(a 7)(a 9) l h z flag d (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16));[exact M|exact P0|eapply and_right;exact origin|exact returned|eapply and_left;exact ident|eapply and_right;exact ident].
Qed.
Definition shifted B u O Y Z cut delta (start:derives G (copied (lam B u)))
 (mo:derives G (offset_table O Y (Succ O) Z (Succ O)))
 (shift:derives G (offset Z (Succ O) cut delta (lam (a 2) body)(lam B u))):derives G (align s r).
Proof.
 pose (rawm:=and_left _ _ _ P0).
 pose (ctx:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1)(p 3)(s 1)(s 2)(s 3) rawm (ArithmeticUniformSweepSite.source_scoped site)).
 pose (selected:=and_right _ _ _ (and_right _ _ _ (scores _ start))).
 assert (scope:derives G (scoped (p 1)(p 3)(s 1)(lam B u))) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact ctx];repeat first [split|exact tt|apply eq_reflexivity|get selected]).
 pose (ident:=offset_fixed G (src X) fp (a 0)(lam (a 2) body) mark (a 5)(Succ Zero)(s 1)(lam B u)(lam (r 2)(r 3))(r 4)(p 1)(p 3) O Y Z cut delta mt pre mq (pass_on _ start) rawm scope mo shift).
 assert (actual:derives G (offset Z (Succ O) cut delta (lam (a 2) body)(lam (r 2)(r 3)))) by (eapply ArithmeticFactTransport.transport;[|exact shift];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;get ident]).
 assert (scoped0:derives G (scoped (p 1)(p 3)(s 1)(lam (r 2)(r 3)))) by (eapply ArithmeticFactTransport.transport;[|exact scope];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;get ident]).
 eapply (splice _ start);eapply (ArithmeticSelectedLambdaComparison.same_stamp G X p (a 0)(a 1)(a 2) body (a 5)(a 7)(a 9) l h z flag d (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16) O Y Z cut delta);
 [exact M|exact P0|eapply and_right;exact origin|exact returned|eapply and_right;exact ident|exact mo|exact actual|exact scoped0].
Qed.
End Call.
End ArithmeticFusedSymbolicSelectedSite.
Print Assumptions ArithmeticFusedSymbolicSelectedSite.direct.
Print Assumptions ArithmeticFusedSymbolicSelectedSite.shifted.
