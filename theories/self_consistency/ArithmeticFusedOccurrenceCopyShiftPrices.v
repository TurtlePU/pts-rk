(** A pure offset retains every binder and application price. The only
    required query witnesses follow the actual shifted operator or go
    back to the original lambda with its unchanged stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticOffsetGradeRecovery ArithmeticOffsetShiftProgram
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyNodes
 ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyShiftActive.
Module ArithmeticFusedOccurrenceCopyShiftPrices.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation offset:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation back:=ArithmeticFusedOccurrenceCopyNodes.backward. Local Abbreviation pack:=(ArithmeticFusedOccurrenceCopyInduction.pack 6).
Local Abbreviation moved:=ArithmeticFusedOccurrenceCopyShiftActive.moved. Local Abbreviation scoped:=ArithmeticFusedOccurrenceCopyShiftActive.scoped.
Definition tables (p a:fs):=And(model(pars p))(And(raw(a 0)(a 1)(Succ(a 0)))(offset(a 2)(a 3)(Succ(a 2))(a 4)(Succ(a 2)))).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition child G p a n m t u l d i h D I H k
 (M:derives G(tables p a))(source:derives G(ent(pars p)d n t l i h))(dest:derives G(ent(pars p)D m u l I H))
 (shift:derives G(moved(pack p a)k t u))(scope:derives G(scoped(pack p a)m u)):derives G(Eq i I).
Proof.
 eapply (ArithmeticOffsetGradeRecovery.offset_grade G(pars p)(pars p)(a 0)(a 1)(a 2)(a 4)(a 3)d n t l i h k(a 5)m u D I H);
 [get M|exact source|get M|exact dest|get M|get M|exact shift|exact scope].
Defined.
Theorem application G Q p a n m f x F y fl xl d i h D I H j k
 (M:derives G(tables p a))(source:derives G(good Q p n(app f x)(stamp j fl xl)))(before:derives G(ent(pars p)d n x xl i h))
 (dest:derives G(ent(pars p)D m y xl I H))(shift:derives G(moved(pack p a)k x y))(scope:derives G(scoped(pack p a)m y))
 (carry:derives G(Imp(key Q true p n f fl i j)(key Q true p m F fl i j))):
 derives G(key Q true p m F fl I j).
Proof.
 pose (old:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ source);pose (q:=ArithmeticFusedOccurrenceCopyPrices.read_entry G Q p n f x fl xl i j d h ltac:(get M)before (and_left _ _ _ old)).
 eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply eq_reflexivity|apply eq_reflexivity|exact (child G p a n m x y xl d i h D I H k M before dest shift scope)|apply eq_reflexivity|exact (imp_elim _ _ _ carry q)].
Qed.
Theorem lambda G Q p a n m A t B u cv dom al bl d bg bh e BG BH ag ah hf k
 (M:derives G(tables p a))(old:derives G(good Q p n(lam A t)(bind cv dom al bl)))(oldbody:derives G(ent(pars p)d(Succ n)t bl bg bh))
 (root:derives G(ent(pars p)e m(lam B u)(bind cv dom al bl)cv hf))(ann:derives G(ent(pars p)e m B al ag ah))
 (newbody:derives G(ent(pars p)e(Succ m)u bl BG BH))(shift:derives G(moved(pack p a)(Succ k)t u))(scope:derives G(scoped(pack p a)(Succ m)u))
 (carry:back G Q p n(lam A t)(bind cv dom al bl)m(lam B u)(bind cv dom al bl)):
 derives G(answers Q p m(lam B u)(bind cv dom al bl)(lam B u)(bind cv dom al bl)).
Proof.
 eapply ArithmeticFusedOccurrenceCopyActivePrices.lambda_header;
 [get M|exact old|exact oldbody|exact root|exact ann|exact newbody|apply eq_reflexivity|
 exact (child G p a(Succ n)(Succ m)t u bl d bg bh e BG BH(Succ k)M oldbody newbody shift scope)|exact carry].
Qed.
End ArithmeticFusedOccurrenceCopyShiftPrices.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftPrices.lambda.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftPrices.application.
