(** An accepting zero-cutoff SubstituteForm and the original Substitute plus
    ReadN receipt have the same output at every worker grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticFusedOuterReadback
 ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypedSourceReadbackBudget ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstituteReadback
 ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceLambda ArithmeticNeutralClassifierReadback ArithmeticFusedOuterCompareRows ArithmeticQuoteOutputSyntax ArithmeticNormalizedProgram
 ArithmeticFusedZeroModelChoice ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticVariableListBounds.
Module ArithmeticFusedHigherReadbackRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation lim:=ArithmeticVariableListBounds.limit.
Local Abbreviation work P op xs:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ(worker_bound P)) op xs).
Local Abbreviation sh:=ArithmeticTypedSourceSubstituteReadback.scope_heads. Local Abbreviation wh:=ArithmeticTypedSourceSingletonReadback.heads.
Local Abbreviation fits:=ArithmeticTypedSourceLeafPackets.fits. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)n U t u x h).
Local Abbreviation cert:=(ArithmeticQuoteOutputSyntax.certificate true). Local Abbreviation ceil:=ArithmeticFusedOuterCompareRows.ceiling.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition packet P L rank n U t out seen x h:=And (conditions L)(And (conditions P)(And (Le (syntax_bound P)(syntax_bound L))
 (And (Le (lim n)(syntax_bound L))(And (Le (lim n)(worker_bound L))(And (fits (syntax_bound L)(sh n U U t))
 (And (fits (worker_bound L)(wh n (lim n) U U))(And (work L ArithmeticHereditaryProgram.SubstituteForm [rank;Zero;n;t;U;out])(rhs P n U t seen x h)))))))).
Lemma packet_ren P L rank n U t out seen x h f:rename_formula f (packet P L rank n U t out seen x h)=packet (rename_parameters f P)(rename_parameters f L)
 (rn f rank)(rn f n)(rn f U)(rn f t)(rn f out)(rn f seen)(rn f x)(rn f h).
Proof. unfold packet;cbn [rename_formula];rewrite !conditions_rename,!ArithmeticTypedSourceLambda.fits_rename,ArithmeticTypedSourceSubstituteReadback.scope_heads_rename,
 ArithmeticTypedSourceSubstituteReadback.heads_rename,!ArithmeticVariableListBounds.limit_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticNeutralClassifierReadback.pair_ren;reflexivity. Qed.
Definition at_reads G P L rank n U t out seen x h a b (r:derives G (packet P L rank n U t out seen x h))
 (ra:derives G (read L n U a U))(rt:derives G (read L (Succ n)t b t)):derives G (Eq seen out).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (ceil P L));intros J f move R F T E m paid.
 pose proof (move _ r) as rows;rewrite packet_ren in rows. pose proof (move _ ra) as u0;rewrite ArithmeticTypedSourcePackets.read_rename in u0.
 pose proof (move _ rt) as t0;rewrite ArithmeticTypedSourcePackets.read_rename in t0. rewrite ArithmeticFusedOuterCompareRows.ceiling_ren in m.
 pose (P1:=rename_parameters f P). pose (L1:=rename_parameters f L). pose (w:=ceil P1 L1). pose (Q:=ArithmeticTypedModelSyntax.instance w R F T E).
 pose (mq:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m). pose (sq:=ArithmeticTypedSourceTransfer.joint _ _ mq).
 assert (ss:derives J (Le w (syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (nn:derives J (Le w (normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert (mp:derives J (conditions P1)) by (field rows).
 assert (pi:derives J (inc P1 Q)) by (apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[exact sq|apply and_intro]];
 eapply transitive;[|exact ss| |exact nn];unfold w,ceil;ArithmeticFusedZeroSelection.pick).
 assert (cover:derives J (ArithmeticTypedSourceSingletonReadback.covers L1 Q)).
 { eapply and_right;eapply (ArithmeticTypedSourceReadbackBudget.from_bound J L1 Q Zero Zero w sq);[|exact ss|exact nn].
   change (derives J (Le (ArithmeticFusedOuterCompareRows.charge L1) w));unfold w,ceil;ArithmeticFusedZeroSelection.pick. }
 assert (pair:derives J (rhs P1 (rn f n)(rn f U)(rn f t)(rn f seen)(rn f x)(rn f h))) by (field rows).
 eapply (ArithmeticFusedOuterReadback.unique J Q (rn f n)(rn f x)(rn f h)(rn f seen)(rn f out));[exact sq| |].
 - exact (ArithmeticTypedSourceTransfer.auxiliary J P1 Q ArithmeticNormalizedProgram.ReadN _ pi (and_right _ _ _ pair)).
 - eapply (ArithmeticTypedSourceSubstituteReadback.classifier J L1 Q (syntax_bound P1)(syntax_table P1)(rn f rank)(rn f n)(rn f U)(rn f t)(rn f x)(rn f U)(rn f a)(rn f b)(rn f t)(rn f out));[|field rows|field rows].
   unfold ArithmeticTypedSourceSubstituteReadback.input;repeat first [exact cover|exact (original_model _ _ mp)|exact (and_left _ _ _ pair)|exact u0|exact t0|field rows|apply and_intro].
Defined.
Definition compare G P L rank n U t out seen x h (r:derives G (packet P L rank n U t out seen x h))
 (arg:derives G (cert (normal_bound L)(normal_table L)n U))(body:derives G (cert (normal_bound L)(normal_table L)(Succ n)t)):derives G (Eq seen out).
Proof.
 eapply ArithmeticFusedOuterCompareRows.open_quote;[exact arg|];intros J f move a ra.
 pose proof (move _ r) as r0;rewrite packet_ren in r0. pose proof (move _ body) as b0;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in b0.
 eapply (ArithmeticFusedOuterCompareRows.open_quote J (rename_parameters f L)(rn f (Succ n))(rn f t));[exact b0|];intros K g lift b rb.
 pose proof (lift _ r0) as rows;rewrite packet_ren in rows. pose proof (lift _ ra) as u0;rewrite ArithmeticTypedSourcePackets.read_rename in u0.
 eapply at_reads;[exact rows|exact u0|exact rb].
Defined.
End ArithmeticFusedHigherReadbackRows.
Print Assumptions ArithmeticFusedHigherReadbackRows.compare.
