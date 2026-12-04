(** Keep the compact certificate width and the label table. Only the raw
    oracle grows; the new six-rule table is built over that very oracle. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticEquality ArithmeticSuccessorDeductions
 ArithmeticModelCarrier ArithmeticIteratedEnvironmentBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank Supply.
From ManuscriptFixedPass Require Allocation.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Conversion.
From ManuscriptCompactEntry Require Packet.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition wide B:=ArithmeticTermTowerBounds.iterate 112 B.
Lemma wide_ren f B:rn f(wide B)=wide(rn f B).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma price_ren f B:rn f(Supply.price B)=Supply.price(rn f B).
Proof. reflexivity. Qed.
Lemma copy G B R H P L K n D E c s h A g
 (raw:derives G(RawViews.old B R))(old:derives G(TypingProgram.model B R(Succ B)H))
 (dst:derives G(RawViews.old(wide B)P))(fresh:derives G(TypingProgram.model B P(Succ(wide B))L))
 (row:derives G(CertificateLabels.paired B K B H n D E c s h A g)):
 derives G(CertificateLabels.paired B K B L n D E c s h A g).
Proof.
 pose(grow:=ArithmeticTermTowerBounds.increasing 112 G B).
 apply and_intro;[|exact(and_right _ _ _ row)].
 eapply(Bank.copy_fact G TypingProgram.program);[apply reflexive|
  apply ArithmeticSuccessorDeductions.successor_monotone;exact grow|
  exact(ArithmeticModelCarrier.original_included _ _ _ _ _ grow raw dst)|exact old|exact fresh|exact(and_left _ _ _ row)].
Qed.
Lemma tables G B Z
 (use:forall J f,mv G J f->forall P L,le J P(Supply.price(wide(rn f B)))->le J L(Supply.price(rn f B))->
 derives J(RawViews.old(wide(rn f B))P)->derives J(TypingProgram.model(rn f B)P(Succ(wide(rn f B)))L)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.raw G(wide B)Zero Zero);intros J f m P fee raw.
 eapply(Supply.open_one Supply.typing J(rn f B)(rn f(wide B))P);intros K g l L cost six.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K _ (Supply.join _ _ _ _ _ m l)(rn g P)L).
 - pose proof(l _ fee)as t;cbn [rename_formula]in t;rewrite price_ren,!rename_term_comp,wide_ren in t;exact t.
 - rewrite <-rename_term_comp;exact cost.
 - change(derives J(RawViews.old(rn f(wide B))P))in raw;pose proof(l _ raw)as t.
   rewrite Allocation.old_ren,rename_term_comp,wide_ren in t;exact t.
 - change(derives K(TypingProgram.model(rn g(rn f B))(rn g P)(Succ(rn g(rn f(wide B))))L))in six.
   rewrite !rename_term_comp,wide_ren in six;exact six.
Qed.
Definition paired B K H (x:env):=CertificateLabels.paired B K B H
 (x 0)(x 1)(x 2)(x 3)(x 4)(x 5)(x 6)(x 7).
Definition packet B (x:env):=Packet.result B(x 0)(x 1)(x 2)(x 3)(x 4)(x 5)(x 6)(x 7).
Lemma pair_ren B K H x f:rename_formula f(paired B K H x)=paired(rn f B)(rn f K)(rn f H)(mapped(rn f)x).
Proof. apply Result.pair_ren. Qed.
Lemma packet_ren B x f:rename_formula f(packet B x)=packet(rn f B)(mapped(rn f)x).
Proof. apply Packet.result_ren. Qed.
Theorem open_packet G B x Z (source:derives G(packet B x))
 (use:forall J f,mv G J f->forall P L K,
 le J P(Supply.price(wide(rn f B)))->le J L(Supply.price(rn f B))->le J K(Supply.price(rn f B))->
 derives J(RawViews.old(wide(rn f B))P)->derives J(TypingProgram.model(rn f B)P(Succ(wide(rn f B)))L)->
 derives J(CertificateLabels.model(rn f B)K)->derives J(paired(rn f B)K L(mapped(rn f)x))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Packet.use _ _ _ _ _ _ _ _ _ _ _ source);intros J f m R H K _ _ kb raw six lab row.
 eapply(tables J(rn f B));intros I g l P L pb lb dst fresh.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)P L(rn g K));
 rewrite <-(rename_term_comp B g f).
 - exact pb.
 - exact lb.
 - exact(l _ kb).
 - exact dst.
 - exact fresh.
 - pose proof(l _ lab)as t;rewrite Conversion.labels_ren in t;exact t.
 - pose proof(l _ raw)as r;rewrite model_rename in r.
   pose proof(l _ six)as t;rewrite TypingViews.model_ren in t.
   pose proof(l _ row)as h;rewrite Result.pair_ren in h.
   unfold paired,mapped. eapply copy;[exact r|exact t|exact dst|exact fresh|].
   repeat rewrite rename_term_comp in h. repeat rewrite rename_term_comp. exact h.
Qed.
Print Assumptions copy.
Print Assumptions open_packet.
