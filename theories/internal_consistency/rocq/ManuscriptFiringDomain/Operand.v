(** Install the operand at the lambda's own domain, reversing the actual
    projected equality. The operand and label can have any head or grade. *)
From Stdlib Require Import List Lia.
From ManuscriptFiringDomain Require Exposure.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptRoundPropagation Require Bank.
From AgreementIntegration Require AgreementProductPacket AgreementProjectedRows AgreementRebase AgreementWitnessJoin.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticTermTowerBounds
 ArithmeticStandardProgressSetup ArithmeticFiniteSetActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation env:=(nat->term).
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition held U H K n D E s h A i := BEx U(CertificateLabels.paired(sh U)(sh K)(sh U)(sh H)
 (sh n)(sh D)(sh E)(Var 0)(sh s)(sh h)(sh A)(sh i)).
Lemma held_ren U H K n D E s h A i f:rename_formula f(held U H K n D E s h A i)=
 held(rn f U)(rn f H)(rn f K)(rn f n)(rn f D)(rn f E)(rn f s)(rn f h)(rn f A)(rn f i).
Proof. unfold held,BEx;cbn [rename_formula];rewrite TypedCap.paired_ren;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G U H K n D E c s h A i (pr:derives G(CertificateLabels.paired U K U H n D E c s h A i)):
 derives G(held U H K n D E s h A i).
Proof. apply(ex_intro _ _ c);unfold held,inst,CertificateLabels.paired,CertificateLabels.row,typed;cbn [subst_formula];
 rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _(Workspace.field _ _ _ _ _ 3(L _ _ _ pr))pr). Qed.

Inductive address:=typing|marks.
Definition key (a:env):=CertificateJoin.conversion_code(a 6)(a 7)(a 3)(unary ESym(a 9)).
Definition addr w a:=match w with typing=>CertificateJoin.type_address(a 0)(a 1)(a 2)(key a)(a 4)(a 7)(a 8)
 | marks=>CertificateJoin.label_address(key a)(a 5) end.
Lemma price G w a b(sm:Workspace.small G a b):derives G(Le(addr w a)(Workspace.price b)).
Proof. pose proof(Workspace.pay G(addr w Var)a b ltac:(destruct w;vm_compute;lia)sm)as fee.
 destruct w;unfold addr,CertificateJoin.type_address,CertificateJoin.label_address in fee |- *;
 rewrite ArithmeticCallSyntax.invoke_subst in fee;cbn [map]in fee;unfold key,CertificateJoin.conversion_code,node in fee;
 repeat first[rewrite ArithmeticTypedVariable.unary_subst in fee|rewrite TypingRows.codes_sub in fee|progress cbn [map subst_term]in fee];exact fee. Qed.

Record bank G (e p:env) b U H K:Type:={
 old_six:derives G(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1));
 old_raw:derives G(model(e 2)(e 3)(Succ(e 2)));old_marks:derives G(CertificateLabels.model(e 4)(e 5));
 projection:AgreementProjectedRows.supply G p; include_raw:derives G(Le(e 2)(p 2));
 input_width:derives G(Le(e 0)b);label_width:derives G(Le(e 4)b);
 code_width:derives G(Le(p 0)b);signed_width:derives G(Le(p 11)b);
 fee:derives G(Le(Workspace.price b)U);
 six:derives G(TypingProgram.model U(p 7)(Succ(p 6))H);labels:derives G(CertificateLabels.model U K)
}.
Arguments old_six {_ _ _ _ _ _ _} _. Arguments old_raw {_ _ _ _ _ _ _} _.
Arguments old_marks {_ _ _ _ _ _ _} _. Arguments projection {_ _ _ _ _ _ _} _.
Arguments include_raw {_ _ _ _ _ _ _} _. Arguments input_width {_ _ _ _ _ _ _} _.
Arguments label_width {_ _ _ _ _ _ _} _. Arguments code_width {_ _ _ _ _ _ _} _.
Arguments signed_width {_ _ _ _ _ _ _} _. Arguments fee {_ _ _ _ _ _ _} _.
Arguments six {_ _ _ _ _ _ _} _. Arguments labels {_ _ _ _ _ _ _} _.
Lemma label_ren U K f:rename_formula f(CertificateLabels.model U K)=CertificateLabels.model(rn f U)(rn f K).
Proof. unfold CertificateLabels.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition move G J f e p b U H K (m:moves G J f)(w:bank G e p b U H K):bank J(act f e)(act f p)(rn f b)(rn f U)(rn f H)(rn f K).
Proof.
 destruct w as [s r l proj inc a b0 c d room t k]. constructor.
 - pose proof(m _ s)as z;rewrite model_ren in z;exact z.
 - pose proof(m _ r)as z;rewrite model_rename in z;exact z.
 - pose proof(m _ l)as z;rewrite label_ren in z;exact z.
 - exact(AgreementProjectedRows.move _ _ _ _ m proj).
 - exact(m _ inc).
 - exact(m _ a).
 - exact(m _ b0).
 - exact(m _ c).
 - exact(m _ d).
 - pose proof(m _ room)as z;cbn[rename_formula]in z;unfold Workspace.price in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
 - pose proof(m _ t)as z;rewrite model_ren in z;exact z.
 - pose proof(m _ k)as z;rewrite label_ren in z;exact z.
Qed.
Definition upper G e p b U H K (w:bank G e p b U H K):derives G(Le b U):=
 transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(fee w).
Definition span G p (s:AgreementProjectedRows.supply G p):derives G(Le(p 2)(p 6)):=
 transitive _ _ _ _ (AgreementProjectedRows.include_small _ _ s)(AgreementProjectedRows.include_large _ _ s).
Definition operand G e p b U H K n D E c s h A i (w:bank G e p b U H K)
 (arg:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)n D E c s h A i)):
 derives G(CertificateLabels.paired U K U H n D E c s h A i).
Proof.
 pose(pr:=projection w);pose(limit:=upper _ _ _ _ _ _ _ w);apply and_intro.
 - eapply AgreementRebase.store;[exact(old_raw w)|exact(AgreementProjectedRows.large _ _ pr)|
   exact(transitive _ _ _ _ (include_raw w)(span _ _ pr))|exact(old_six w)|exact(six w)|
   exact(transitive _ _ _ _ (input_width w)limit)|exact(L _ _ _ arg)].
 - eapply(Bank.copy_fact _ CertificateLabels.program);[exact(transitive _ _ _ _ (label_width w)limit)|apply reflexive|
   apply ArithmeticStandardProgressSetup.included_identity|exact(old_marks w)|exact(labels w)|exact(R _ _ _ arg)].
Qed.
Lemma rebuild G e p b U H K n D E c s h A C i aa cc t (w:bank G e p b U H K)
 (arg:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (dom:derives G(fact(p 1)(Succ(p 0))Code[n;A;aa]))(caller:derives G(fact(p 1)(Succ(p 0))Code[n;C;cc]))
 (edge:derives G(fact(p 12)(Succ(p 11))Tree[n;t;aa;cc])):
 derives G(held U H K n D E s h A i).
Proof.
 pose(proj:=projection w);pose(limit:=upper _ _ _ _ _ _ _ w).
 pose(a:=fun j=>nth j[n;D;E;c;s;h;C;A;i;t]Zero).
 assert(sm:Workspace.small G a b).
 { intros [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]];first[
   eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 0(L _ _ _ arg))|exact(Workspace.field _ _ _ _ _ 1(L _ _ _ arg))|
   exact(Workspace.field _ _ _ _ _ 2(L _ _ _ arg))|exact(Workspace.field _ _ _ _ _ 3(L _ _ _ arg))|
   exact(Workspace.field _ _ _ _ _ 4(L _ _ _ arg))|exact(Workspace.field _ _ _ _ _ 5(L _ _ _ arg))|
   exact(Workspace.field _ _ _ _ _ 6(L _ _ _ arg))]|exact(input_width w)]|
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(R _ _ _ arg))(label_width w))|
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 dom)(code_width w))|
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 edge)(signed_width w))|destruct j;apply zero]. }
 pose(copycode:=fun xs=>AgreementRebase.store G (p 2)(p 3)(p 0)(p 1)(p 6)(p 7)U H Code xs
  (AgreementProjectedRows.original _ _ proj)(AgreementProjectedRows.large _ _ proj)(span _ _ proj)
  (AgreementProjectedRows.source _ _ proj)(six w)(transitive _ _ _ _ (code_width w)limit)).
 pose(cp:=AgreementRebase.store G (p 6)(p 7)(p 11)(p 12)(p 6)(p 7)U H Tree _
  (AgreementProjectedRows.large _ _ proj)(AgreementProjectedRows.large _ _ proj)(reflexive _ _)
  (AgreementProjectedRows.final _ _ proj)(six w)(transitive _ _ _ _ (signed_width w)limit)edge).
 pose(reg:=fun j=>nth j[n;t;aa;cc]Zero).
 assert(fields:Workspace.small G reg b).
 { intros [|[|[|[|j]]]];first[exact(sm 0)|exact(sm 9)|
 exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 edge)(signed_width w))|
 exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 edge)(signed_width w))|destruct j;apply zero]. }
 pose(sym:=fst(EquationStorage.store G U (p 7)(Succ(p 6))H b EquationProgram.sym reg (six w)fields(fee w)
  (and_intro _ _ _ cp(eq_reflexivity _ _))(eq_reflexivity _ _))).
 apply(put _ _ _ _ _ _ _ (key a)).
 exact(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (six w)(labels w)(reflexive _ _)
  (operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w arg)(copycode _ caller)(copycode _ dom)sym
  (transitive _ _ _ _ (price G typing a b sm)(fee w))(transitive _ _ _ _ (price G marks a b sm)(fee w))).
Qed.

Lemma from_fields G e p q b U H K n D E c s h A B C D' i (w:bank G e p b U H K)
 (arg:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (fields:derives G(AgreementProductPacket.fields(p 0)(p 1)(p 11)(p 12)(q 13)(q 14)n A B C D')):
 derives G(held U H K n D E s h A i).
Proof.
 unfold AgreementProductPacket.fields in fields.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact fields].
 match goal with |-derives (?F::?G0) _ =>
   pose(m:=fun X (v:derives G X)=>under _ F _ (ArithmeticBoundedQuantifierBlocks.push 4 (p 0) G X v));
   pose(row:=here G0 F);pose(J:=F::G0) end.
 pose(f:=fun j=>4+j). pose(w':=move G J f _ _ _ _ _ _ m w).
 unfold ArithmeticQuantifierBlocks.raise;rewrite held_ren.
 pose proof(m _ arg)as operand';unfold ArithmeticQuantifierBlocks.raise in operand';rewrite TypedCap.paired_ren in operand'.
 pose(left:=L _ _ _ row). pose(right:=L _ _ _(R _ _ _ row)).
 pose(path:=L _ _ _(R _ _ _(R _ _ _(R _ _ _(R _ _ _ row))))).
 eapply(AgreementWitnessJoin.read _ _ _ _ _ _ _ path);intros I g t mv edge.
 rewrite held_ren. pose(w'':=move _ _ _ _ _ _ _ _ _ mv w').
 pose proof(mv _ left)as a;pose proof(mv _ right)as d.
 unfold ErasureFunctionViews.erases in a,d;rewrite fact_rename in a,d.
 pose proof(mv _ operand')as term;rewrite TypedCap.paired_ren in term.
 exact(rebuild I (act g(act f e))(act g(act f p))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w'' term a d edge).
Qed.
Lemma retarget G U H K n D E c s h C A i
 (eq:derives G(Eq A C))(arg:derives G(CertificateLabels.paired U K U H n D E c s h C i)):
 derives G(held U H K n D E s h A i).
Proof.
 apply(put _ _ _ _ _ _ _ c);apply and_intro;[|exact(R _ _ _ arg)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;C;i]);[|exact(L _ _ _ arg)].
 repeat split;first[apply eq_reflexivity|apply symmetry;exact eq|exact tt].
Qed.
Theorem at_domain G e p q b U H K n D E c s h a d ac dc A B C D' i
 (w:bank G e p b U H K)(arg:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)n D E c s h C i))
 (agr:derives G(Exposure.agreement p q n a d ac dc A B C D')):
 derives G(held U H K n D E s h A i).
Proof.
 eapply or_elim;[exact(R _ _ _(R _ _ _ agr))| |].
 - eapply retarget;[eapply and_left,here|apply under;exact(operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w arg)].
 - match goal with |-derives (?F::?J) _ => pose(m:=fun X (v:derives G X)=>under _ F _ v);pose(hi:=here J F);pose(ctx:=F::J) end.
   assert(w':bank ctx e p b U H K).
   { destruct w as [s0 r l pr inc i0 l0 a0 b0 fee0 t k];constructor;try(apply m;assumption).
     destruct pr;constructor;intros;apply m;auto. }
   exact(from_fields _ e p q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w' (m _ arg) hi).
Qed.
Print Assumptions at_domain.
