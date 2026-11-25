(** Internal bounded induction through all retained binders. A proof of
    the non-lambda cases and a reconstruction from each genuine bounded
    child suffice for the supplied bounded site property at any clock. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticGuardedOperandCases ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicSiteSuccessor ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicPlateauPredicate ArithmeticParallelPassObservation
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedSymbolicPlateauInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation step:=ArithmeticFusedSymbolicSiteStep.step.
Local Abbreviation value:=ArithmeticFusedSymbolicPlateauPredicate.value. Local Abbreviation row:=ArithmeticFusedSymbolicPlateauPredicate.row.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation lam:=(binary TLam).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Lemma value_comp A env s f g:value A (ren g (ren f env)) s=value A (ren (fun i=>g(f i))env) s.
Proof. apply ArithmeticFusedSymbolicPlateauPredicate.value_ext;[intro j;unfold ren;apply ArithmeticEquality.rename_term_comp|reflexivity]. Qed.
Lemma state_comp Q p q f g s:state (rename_parameters g (rename_parameters f Q))(ren g (ren f p))(ren g (ren f q))s=
 state (rename_parameters (fun i=>g(f i))Q)(ren (fun i=>g(f i))p)(ren (fun i=>g(f i))q)s.
Proof. unfold state,ArithmeticFusedSymbolicSite.receipt,ren;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma point_comp Q p q f g s a v:point (rename_parameters g (rename_parameters f Q))(ren g (ren f p))(ren g (ren f q))s a v=
 point (rename_parameters (fun i=>g(f i))Q)(ren (fun i=>g(f i))p)(ren (fun i=>g(f i))q)s a v.
Proof. unfold point;rewrite state_comp,ArithmeticCapturedBetaEndpoint.model_comp;reflexivity. Qed.
Record cases G Q p q A env:=Cases {
 stopped:forall J f s,mv G J f->derives J (state (rename_parameters f Q)(ren f p)(ren f q)s)->
 derives J (Not(lambda(s 4)))->derives J (value A (ren f env)s);
 retained:forall J f s a v,mv G J f->derives J (state (rename_parameters f Q)(ren f p)(ren f q)s)->
 derives J (point (rename_parameters f Q)(ren f p)(ren f q)s a v)->derives J (value A (ren f env)v)->derives J (value A (ren f env)s)}.
Definition raise G Q p q A env J f (m:mv G J f)(c:cases G Q p q A env):cases J (rename_parameters f Q)(ren f p)(ren f q) A (ren f env).
Proof.
 destruct c as [stop ret];constructor.
 - intros K g s move site neutral;rewrite state_comp in site;rewrite value_comp;apply (stop K (fun i=>g(f i))s (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) site neutral).
 - intros K g s a v move site next tail;rewrite state_comp in site;rewrite point_comp in next;rewrite value_comp in tail|-*.
   exact (ret K (fun i=>g(f i))s a v (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) site next tail).
Defined.
Definition open_step G Q p q s a X (actual:derives G (step Q p q s a))
 (use:forall J f v,mv G J f->derives J (point (rename_parameters f Q)(ren f p)(ren f q)(ren f s)(rn f a)v)->derives J (rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact actual];unfold ArithmeticQuantifierBlocks.raise;
 eapply (use _ (fun i=>18+i) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition zero G Q p q A env:derives G (row Q p q A env Zero).
Proof. apply ArithmeticFusedSymbolicPlateauPredicate.introduce;intros J f s m stamp site;apply false_elim.
 eapply ArithmeticFusedSymbolicRecursiveTyping.empty;eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[exact stamp|field site]. Qed.
Definition on_return G Q p q A env s i ann b (cq:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))(methods:cases G Q p q A env)
 (ih:derives G (row Q p q A env i))(site:derives G (state Q p q s))(age:derives G (Eq(s 15)(Succ i)))
 (lit:derives G (Eq (s 4)(lam ann b))):derives G (value A env s).
Proof.
 pose (actual:=ArithmeticFusedSymbolicSiteSuccessor.at_site _ _ _ _ _ _ _ cq mp mq site lit).
 eapply open_step;[exact actual|]. intros J f v m witness;rewrite ArithmeticFusedSymbolicPlateauPredicate.value_ren.
 pose proof (m _ site) as sv;rewrite ArithmeticFusedSymbolicSite.state_ren in sv.
 eapply (retained _ _ _ _ _ _ methods J f (ren f s)(rn f ann)v m sv witness).
 pose proof (m _ ih) as old;rewrite ArithmeticFusedSymbolicPlateauPredicate.row_ren in old.
 eapply ArithmeticFusedSymbolicPlateauPredicate.use;[exact old| |exact (and_left _ _ _ witness)].
 eapply imp_elim;[apply arithmetic,successor_injective|]. eapply transitivity;[|exact (m _ age)];field (and_right _ _ _ witness).
Qed.
Definition successor G Q p q A env i (cq:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))(methods:cases G Q p q A env)
 (ih:derives G (row Q p q A env i)):derives G (row Q p q A env (Succ i)).
Proof.
 apply ArithmeticFusedSymbolicPlateauPredicate.introduce;intros J f s m age site.
 pose proof (m _ cq) as qc;rewrite conditions_rename in qc.
 eapply (ArithmeticGuardedOperandCases.choose J (rename_parameters f Q)(Succ(s 0))(s 1)(s 4)(s 5));[exact qc|exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ site))))| |].
 - intros K g move neutral;rewrite ArithmeticFusedSymbolicPlateauPredicate.value_ren,value_comp. pose proof (move _ site) as sv;rewrite ArithmeticFusedSymbolicSite.state_ren,state_comp in sv.
   exact (stopped _ _ _ _ _ _ methods K (fun i=>g(f i))(ren g s)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) sv neutral).
 - intros K g a b move literal;rewrite ArithmeticFusedSymbolicPlateauPredicate.value_ren,value_comp.
   pose (fg:=fun i=>g(f i));pose (all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m move).
   pose proof (move _ site) as sv;rewrite ArithmeticFusedSymbolicSite.state_ren,state_comp in sv.
   pose proof (all0 _ ih) as old;rewrite ArithmeticFusedSymbolicPlateauPredicate.row_ren in old.
   pose proof (move _ age) as eq;cbn [rename_formula rename_term] in eq;rewrite ArithmeticEquality.rename_term_comp in eq.
   eapply (on_return K (rename_parameters fg Q)(ren fg p)(ren fg q)A(ren fg env)(ren g s)(rn fg i)a b);
   [rewrite <-conditions_rename;apply all0;exact cq|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply all0;exact mp|
   rewrite <-ArithmeticParallelPassObservation.frame_rename;apply all0;exact mq|exact (raise _ _ _ _ _ _ _ _ all0 methods)|exact old|exact sv|exact eq|exact literal].
Qed.
Theorem all G Q p q A env (cq:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))(b:bounded A)(methods:cases G Q p q A env):
 derives G (All (ArithmeticFusedSymbolicPlateauPredicate.predicate Q p q A env)).
Proof.
 apply ArithmeticOrderDeductions.induct;[apply ArithmeticFusedSymbolicPlateauPredicate.bounded_row;exact b|rewrite ArithmeticFusedSymbolicPlateauPredicate.inst_row;apply zero|].
 rewrite ArithmeticFusedSymbolicPlateauPredicate.next_row;apply all_intro,imp_intro.
 match goal with |-derives (?h::?c) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G h) end.
 apply successor;[rewrite <-conditions_rename;apply m;exact cq|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact mp|
 rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact mq|exact (raise _ _ _ _ _ _ _ _ m methods)|apply here].
Qed.
Definition result G Q p q A env s (cq:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))(b:bounded A)(methods:cases G Q p q A env)
 (site:derives G (state Q p q s)):derives G (value A env s).
Proof. pose proof (all_elim _ _ (s 15)(all _ _ _ _ _ _ cq mp mq b methods)) as r;rewrite ArithmeticFusedSymbolicPlateauPredicate.inst_row in r;
 eapply ArithmeticFusedSymbolicPlateauPredicate.use;[exact r|apply eq_reflexivity|exact site]. Qed.
End ArithmeticFusedSymbolicPlateauInduction.
Print Assumptions ArithmeticFusedSymbolicPlateauInduction.result.
