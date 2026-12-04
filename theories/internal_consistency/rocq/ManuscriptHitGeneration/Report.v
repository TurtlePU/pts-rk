(** The local block stores A, body, body marks, B, i, j and the two
    physical certificate numbers. Parameters list the shared banks, depth,
    two contexts, operand wires, fired outputs, caller family and grades. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptFiringDomain Require Operand.
From ManuscriptHitGeneration Require Family.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition fields W R V H K n D E u v x y C i j F :env:=fun k=>nth k[W;R;V;H;K;n;D;E;u;v;x;y;C;i;j;F]Zero.
Definition witnesses A b h B i j k q :env:=fun t=>nth t[A;b;h;B;i;j;k;q]Zero.
Definition body(a r:env):=CertificateLabels.paired(a 2)(a 4)(a 2)(a 3)(Succ(a 5))(TypingProgram.extend(a 6)(r 0))(TypingProgram.extend(a 7)(r 4))
 (r 6)(r 1)(r 2)(r 3)(r 5).
Definition operand(a r:env):=CertificateLabels.paired(a 2)(a 4)(a 2)(a 3)(a 5)(a 6)(a 7)(r 7)(a 8)(a 9)(r 0)(r 4).
Definition cut(a:env)u b x:=fact(a 1)(Succ(a 0))Substitute[Zero;u;b;x].
Definition result(a r:env):=And(body a r)(And(operand a r)
 (And(cut a(a 8)(r 1)(a 10))(And(cut a(a 9)(r 2)(a 11))(And(Eq(a 13)(r 4))(And(Eq(a 14)(r 5))
 (And(Family.comparison(a 2)(a 3)(a 5)(r 3)(a 12))(Eq(a 15)(lam(r 0)(r 1))))))))).
Definition template:=result(fun i=>Var(8+i))Var.
Definition packet (a:env):=locals 8(a 2)template [] a.
Lemma family_sub V H n B D f:subst_formula f(Family.comparison V H n B D)=Family.comparison(st f V)(st f H)(st f n)(st f B)(st f D).
Proof. unfold Family.comparison,Family.packet;cbn [subst_formula];rewrite locals_sub;reflexivity. Qed.
Lemma result_sub a r f:subst_formula f(result a r)=result(mapped(st f)a)(mapped(st f)r).
Proof. unfold result,body,operand,CertificateLabels.paired,CertificateLabels.row,typed,cut,TypingProgram.extend,lam;
 cbn [subst_formula];rewrite !fact_subst,family_sub;cbn [map];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma at_fields a r:RoundLogic.call template(front 8 r++[])a=result a r.
Proof. unfold RoundLogic.call,template;rewrite result_sub;reflexivity. Qed.
Lemma packet_ren a f:rename_formula f(packet a)=packet(act f a).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma put G a A b h B i j k q (r:=witnesses A b h B i j k q)(d:derives G(result a r)):derives G(packet a).
Proof.
 pose(fstrow:=and_left _ _ _(and_left _ _ _ d));pose(mark:=and_right _ _ _(and_left _ _ _ d)).
 pose(second:=and_left _ _ _(and_left _ _ _(and_right _ _ _ d))).
 apply(RoundLogic.introduce _ _ _ _ _ _ r);[|rewrite at_fields;exact d].
 intros [|[|[|[|[|[|[|[|z]]]]]]]] small;try lia.
 all:first[exact(Workspace.field _ _ _ _ _ 5 second)|exact(Workspace.field _ _ _ _ _ 4 fstrow)|exact(Workspace.field _ _ _ _ _ 1 mark)|
 exact(Workspace.field _ _ _ _ _ 5 fstrow)|exact(Workspace.field _ _ _ _ _ 6 second)|exact(Workspace.field _ _ _ _ _ 6 fstrow)|
 exact(Workspace.field _ _ _ _ _ 3 fstrow)|exact(Workspace.field _ _ _ _ _ 3 second)].
Qed.
Theorem open_packet G a Z (known:derives G(packet a))
 (use:forall J f,moves G J f->forall r,derives J(body(act f a)r)->derives J(operand(act f a)r)->
 derives J(cut(act f a)(rn f(a 8))(r 1)(rn f(a 10)))->derives J(cut(act f a)(rn f(a 9))(r 2)(rn f(a 11)))->
 derives J(Eq(rn f(a 13))(r 4))->derives J(Eq(rn f(a 14))(r 5))->
 derives J(Family.comparison(rn f(a 2))(rn f(a 3))(rn f(a 5))(r 3)(rn f(a 12)))->derives J(Eq(rn f(a 15))(lam(r 0)(r 1)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ _ _ _ _ _ _ known);intros J f m r bound data.
 rewrite at_fields in data;apply(use J f m r);repeat first[exact data|exact(and_left _ _ _ data)|let H:=fresh in pose proof(and_right _ _ _ data)as H;clear data;rename H into data].
Qed.
Definition held(a r:env):=Operand.held(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(r 0)(r 4).
Lemma assemble G a A b h B i j k (r:=witnesses A b h B i j k Zero)
 (body0:derives G(body a r))(op:derives G(held a r))
 (cs:derives G(cut a(a 8)b(a 10)))(ch:derives G(cut a(a 9)h(a 11)))
 (di:derives G(Eq(a 13)i))(dj:derives G(Eq(a 14)j))(family:derives G(Family.comparison(a 2)(a 3)(a 5)B(a 12)))(head:derives G(Eq(a 15)(lam A b))):
 derives G(packet a).
Proof.
 eapply ex_elim;[exact op|];match goal with |-derives (?F::?J) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(arg:=and_right _ _ _(here J F))end.
 unfold shift_formula;rewrite packet_ren.
 apply(put _ _ (rn S A)(rn S b)(rn S h)(rn S B)(rn S i)(rn S j)(rn S k)(Var 0)).
 pose proof(m _ body0)as old;unfold body,r,witnesses in old;rewrite TypedCap.paired_ren in old;
 cbn [nth rn]in old;unfold TypingProgram.extend in old;rewrite !ArithmeticBinaryConstructors.binary_rename in old.
 pose proof(m _ cs)as s;pose proof(m _ ch)as t;unfold cut in s,t;rewrite fact_rename in s,t.
 pose proof(m _ family)as rel;rewrite Family.comparison_ren in rel.
 pose proof(m _ head)as head0;cbn [rename_formula]in head0;unfold lam in head0;rewrite ArithmeticBinaryConstructors.binary_rename in head0.
 exact(and_intro _ _ _ old(and_intro _ _ _ arg(and_intro _ _ _ s(and_intro _ _ _ t(and_intro _ _ _ (m _ di)(and_intro _ _ _ (m _ dj)(and_intro _ _ _ rel head0))))))).
Qed.
Print Assumptions open_packet.
