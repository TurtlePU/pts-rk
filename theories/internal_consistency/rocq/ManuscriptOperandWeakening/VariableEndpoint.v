(** Public newest-binder weakening for any six-rule certificate of an open
    variable, including an arbitrary conversion spine and arbitrary input
    marks. The outgoing proof number is at most the input number squared. *)
From Stdlib Require Import List.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant.
From ManuscriptOperandWeakening Require VariableFrame VariableSpine Result Install Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Definition params(a:env) LV LH X O n D E C j g idx oldh u v:env:=fun i=>nth i
 [a 6;a 1;a 2;a 3;a 4;a 5;a 0;a 7;a 8;a 9;a 10;a 11;LV;LH;X;O;n;D;E;ext D C;ext E j;var idx;oldh;u;v;g;Zero;C;j;idx]Zero.
Definition visible n D E C j g:=[Succ n;D;E;C;j;g;ext D C;ext E j].
Theorem weaken G a LV LH X O n D E C j c idx marks T g u v U (F:derives G(funded a))
 (source_labels:derives G(CertificateLabels.model LV LH))(target_labels:derives G(CertificateLabels.model X O))
 (labels_room:derives G(Le(Workspace.price(a 6))X))(lookup_room:derives G(Le(Workspace.price(a 6))(a 8)))
 (room:Install.fit G(a 6)(visible n D E C j g))
 (decl:derives G(fact(a 9)(Succ(a 8))Code[C]))
 (wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)(ext E j)))
 (source:derives G(CertificateLabels.paired LV LH(a 0)(a 1)n D E c(var idx)marks T g))
 (subject_shift:derives G(graph(a 6)(a 7)Zero(var idx)u))(label_shift:derives G(graph(a 6)(a 7)Zero marks v))
 (type_shift:derives G(graph(a 6)(a 7)Zero T U)):
 derives G(Result.proof_at X O(a 10)(a 11)(Succ n)(ext D C)(ext E j)c u v U g).
Proof.
 pose(e:=params a LV LH X O n D E C j g idx marks u v).
 apply(VariableSpine.transport G e c T U);[|exact source|exact type_shift].
 apply and_intro.
 - unfold VariableFrame.facts;cbn[ArithmeticClauseInvariant.formulas].
   repeat match goal with |-derives _ (And _ _)=>apply and_intro;[first[assumption|apply eq_reflexivity]|] end;apply eq_reflexivity.
 - pose(ub:=ShiftFrame.field _ _ _ _ _ 2 subject_shift);pose(vb:=ShiftFrame.field _ _ _ _ _ 2 label_shift).
   unfold VariableFrame.registers;cbn[map ArithmeticClauseInvariant.formulas].
   repeat match goal with |-derives _ (And _ _)=>apply and_intro;[first[assumption|apply room;cbn[e params visible nth In];tauto]|]end;apply eq_reflexivity.
Qed.
Print Assumptions weaken.
