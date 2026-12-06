(** Reconstruct both receiving telescopes below a retained lambda. Its
    physical source context contains an erasure of the annotation. Shift
    that erasure in fixed banks and write the actual six-rule ctx_cons. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticContextInsertionSyntax
 ArithmeticShiftOutputScope ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require DomainRow WeakBinder.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptErasureShift Require Induction.
From ManuscriptSignedShift Require ScopedShift.
From ManuscriptOperandWeakening Require Conversion Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation wf:=VariablePremises.wf.
Definition result a n D E A g:=And(wf(a 10)(a 11)(Succ(Succ n))(ext D A)(ext E g))
 (raw(a 6)(a 7)Context[Succ(Succ n);ext D A]).
Lemma result_ren a n D E A g f:rename_formula f(result a n D E A g)=
 result(mapped(rn f)a)(rn f n)(rn f D)(rn f E)(rn f A)(rn f g).
Proof. unfold result,raw;cbn[rename_formula];rewrite VariablePremises.wf_ren,fact_rename;
 unfold ext;cbn[map rn];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma with_erasure G a n D E k A s A' c g
 (F:derives G(funded a))(cut:derives G(Le k n))(inc:derives G(Le D(a 6)))(eg:derives G(Le E(a 6)))
 (ctx:derives G(raw(a 6)(a 7)Context[Succ n;D]))
 (address:derives G(Le(invoke Context[Succ(Succ n);ext D A'])(a 6)))
 (w:derives G(wf(a 10)(a 11)(Succ n)D E))(e:derives G(erases(a 0)(a 1)n A s))
 (grade:derives G(raw(a 2)(a 3)Natural[c;g]))(edge:derives G(graph(a 6)(a 7)k A A')):
 derives G(result a n D E A' g).
Proof.
 pose(M:=base _ _ F);apply and_intro.
 - eapply(ScopedShift.shifted G a n k s _ M cut(Resources.erased _ _ _ _ _ F e)).
   intros J f m s' sh _;rewrite VariablePremises.wf_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
   pose(b:=mapped(rn f)a);pose proof(m _ F)as ff;rewrite funded_ren in ff;pose(mm:=base _ b ff).
   pose proof(m _ w)as dst;rewrite VariablePremises.wf_ren in dst.
   pose proof(m _ e)as er;rewrite erases_ren in er.
   pose proof(m _ grade)as nu;unfold raw in nu;rewrite fact_rename in nu.
   pose proof(m _ edge)as dom;rewrite graph_ren in dom.
   pose(num:=old_shift J b _ _ ff nu).
   pose(fm:=ManuscriptErasureShift.Induction.walk J b _ _ _ _ _ _ ff(m _ cut)er dom sh).
   apply(WeakBinder.telescope J(b 10)(b 11)(b 8)(b 9)(b 6)(rn f n)(rn f D)(rn f E)(rn f A')(rn f c)(rn f g)s'
     (target_six _ _ mm)(six_room _ _ mm));[|exact dst|exact fm|exact(old_end J b _ _ ff nu)].
   apply Install.at_field;repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _) end.
   all:first[exact(m _ inc)|exact(m _ eg)|exact(ShiftFrame.field _ _ _ _ _ 2 dom)|exact(ShiftFrame.field _ _ _ _ _ 2 sh)|
     exact(ShiftFrame.field _ _ _ _ _ 0 num)|exact(ShiftFrame.field _ _ _ _ _ 1 num)|exact(m _ (ShiftFrame.field _ _ _ _ _ 0 ctx))].
 - apply ArithmeticContextConstructors.extension;[exact(shift_raw _ _ M)|exact ctx| |exact address].
   exact(ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ M)(shift_raw _ _ M)(shift_room _ _ M)cut(Resources.source _ _ _ _ _ F e)edge).
Qed.
Theorem lift G a b n C L D E k A A' c g
 (F:derives G(funded a))(cut:derives G(Le k n))(fits:Install.fit G b[n;D;E;A'])(room:derives G(Le(Workspace.price b)(a 6)))
 (old:derives G(wf(a 0)(a 1)(Succ n)(ext C A)(ext L g)))
 (ctx:derives G(raw(a 6)(a 7)Context[Succ n;D]))(w:derives G(wf(a 10)(a 11)(Succ n)D E))
 (grade:derives G(raw(a 2)(a 3)Natural[c;g]))(edge:derives G(graph(a 6)(a 7)k A A')):
 derives G(result a n D E A' g).
Proof.
 pose(t:=invoke Context[Succ(Succ(Var 0));ext(Var 1)(Var 3)]).
 pose proof(Workspace.pay G t _ b ltac:(vm_compute;lia)(Install.at_field _ _ _ fits))as p.
 unfold t,ext in p;rewrite ArithmeticCallSyntax.invoke_subst in p;cbn[map]in p;rewrite ArithmeticContextInsertionSyntax.binary_subst in p.
 pose(fee:=transitive _ _ _ _ p room).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)room).
 eapply(DomainRow.with_erasure G _ _ _ _ n C L A g _ (source_six _ _(base _ _ F))old);intros J f mv s er;rewrite result_ren.
 pose proof(mv _ F)as ff;rewrite funded_ren in ff.
 pose proof(mv _ fee)as paid;cbn[rename_formula]in paid;rewrite ArithmeticCallSyntax.invoke_rename in paid;cbn[map rn]in paid;rewrite ArithmeticBinaryConstructors.binary_rename in paid.
 pose proof(mv _ ctx)as cc;pose proof(mv _ grade)as ng;unfold raw in cc,ng;rewrite fact_rename in cc,ng.
 pose proof(mv _ w)as dst;rewrite VariablePremises.wf_ren in dst.
 pose proof(mv _ edge)as sh;rewrite graph_ren in sh.
 apply(with_erasure J(mapped(rn f)a)(rn f n)(rn f D)(rn f E)(rn f k)(rn f A)s(rn f A')(rn f c)(rn f g)ff(mv _ cut));
 [exact(mv _ (transitive _ _ _ _ (fits D ltac:(cbn;tauto))inc))|exact(mv _ (transitive _ _ _ _ (fits E ltac:(cbn;tauto))inc))|
 exact cc|exact paid|exact dst|exact er|exact ng|exact sh].
Qed.
Print Assumptions lift.
