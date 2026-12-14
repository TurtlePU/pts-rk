(** Pay a selected occurrence with precisely the current operand; a surviving
    occurrence pays only for its actual written index in the CVar shell. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticModelCarrier.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassPreservation Require VariableCertificate VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassVariableDeletion Require Branches Contexts.
From ManuscriptDeletedVariable Require UnderBinder.
From ManuscriptOperandWeakening Require Result VariableMarks.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptDeletionWalk Require Import Invariant Rules Services VariableCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Ltac section_of h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in section_of r].
Theorem deduct:branch(fixed Var)ax_var.
Proof.
 intros G p a w env M head locals children original IH fit req;rewrite fixed_sub in env.
 pose(local:=and_left _ _ _ req).
 pose(b:=raw_banks _ p env);pose(x:=coords ax_var a).
 pose(e:=UnderBinder.registers(bank p)(w 1)(a 1)(w 3)(a 2)(w 4)(w 2)(w 5)(w 6)(w 7)(w 8)
 (a 3)(a 5)(a 6)(w 11)(w 12)(w 13)(w 9)(p 14)(p 15)(p 16)(p 17)(p 22)).
 assert(fr:derives G(frame p x w))by(section_of local).
 assert(fs:derives G(sizes p x w))by(section_of local).
 pose(pr:=and_right _ _ _ req).
 assert(label:derives G(CertificateLabels.row(p 18)(p 19)(VariablePremises.proof_of(a 3))(w 10)))by(section_of local).
 pose(tag:=VariableMarks.at_leaf _ _ _ _ _(receiver _ p 2 _ eq_refl env)label).
 pose(wfit:=fun i(hi:i<16)=>transitive _ _ _ _(fit i hi)(receiver _ p 9 _ eq_refl env)).
 assert(site:Branches.site G e).
 { constructor.
   - apply(UnderBinder.prefix_banks G(bank p)e b);intros i hi;do 12(destruct i as [|i];[reflexivity|]);lia.
   - exact(receiver _ p 0 _ eq_refl env).
   - exact(receiver _ p 1 _ eq_refl env).
   - unfold VariableCertificate.room;repeat first[apply and_intro|exact(receiver _ p 7 _ eq_refl env)|
      exact(receiver _ p 4 _ eq_refl env)|exact(and_left _ _ _ fs)|apply wfit;lia].
   - exact(receiver _ p 5 _ eq_refl env).
   - section_of fr.
   - section_of fr.
   - section_of fr.
   - section_of fr.
   - section_of local.
   - section_of local.
   - eapply(ArithmeticFactTransport.transport _ _ _ _ [w 2;w 6;w 10;w 12]);[|section_of local].
     exact(eq_reflexivity _ _,(eq_reflexivity _ _,(tag,(eq_reflexivity _ _,tt)))).
   - section_of local. }
 pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(N:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc Natural _ (original 0 _ _ eq_refl)).
 pose(grade:=Bank.copy_fact _ TypingProgram.program _ _ _ _ _ _ _ _ _ _ (receiver _ p 10 _ eq_refl env)
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ inc)
   (ArithmeticModelCarrier.original_included _ _ _ _ _ inc(model_at b 0 ltac:(simpl;auto))(model_at b 10 ltac:(simpl;tauto)))
   M(receiver _ p 0 _ eq_refl env)(children 1 _ _ eq_refl)).
 eapply(VariableCases.choose G e (a 4)_ site N(original 1 _ _ eq_refl)grade);
 [intros J f mv chosen|intros J f idx mv shape survivor].
 all:rewrite answer_ren;pose(pp:=mapped(rn f)p);pose(xx:=mapped(rn f)x);pose(ww:=mapped(rn f)w);
 pose proof(mv _ (receiver _ p 3 _ eq_refl env))as table;rewrite Rewrite.table_ren in table;
 pose proof(mv _ (receiver _ p 6 _ eq_refl env))as room;cbn[rename_formula]in room;rewrite ArithmeticTermTowerBounds.iterate_rename in room;
 pose proof(mv _ pr)as fund;rewrite credit_ren in fund.
 - apply(put J pp xx ww(ww 9));apply and_intro;[exact chosen|].
   exact(Constructors.selected J(pp 21)(pp 23)(pp 24)(pp 20)(ww 9)(ww 14)(ww 15)(xx 0)
     table room ltac:(section_of fund) ltac:(section_of fund) ltac:(section_of fund) ltac:(section_of fund)).
 - pose(new:=fun _:nat=>idx).
   pose(old:=mapped(rn f)a).
   assert(key:xx 0=VariablePremises.proof_of(old 3))by(apply VariablePremises.proof_ren).
   pose(fit_x:=mv _ (and_left _ _ _(and_right _ _ _ fs))).
   pose(idx_fit:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
     (ArithmeticPairDeductions.right_bound J(atom TVar)idx))(left_equality _ _ _ _ shape fit_x)).
   apply(put J pp xx ww(VariablePremises.proof_of idx));apply and_intro;[exact survivor|].
   rewrite key;apply(Constructors.typing J(pp 21)(pp 23)(pp 24)(pp 20)(ww 9)(ww 14)(ww 15)
    SubjectTags.variable_case old new new table room ltac:(section_of fund)ltac:(section_of fund)ltac:(section_of fund)).
   + change(derives J(Le(VariablePremises.proof_of(old 3))(Double.ceiling(ww 15))));rewrite <-key;section_of fund.
   + exact(tt,(idx_fit,tt)).
Qed.
Print Assumptions deduct.
