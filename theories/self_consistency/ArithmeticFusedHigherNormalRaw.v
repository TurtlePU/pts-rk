(** An accepting hereditary substitution fixes its ordinary contractum when
    that contractum is already normal. The worker grade is unrestricted. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticFusedHigherReadback
 ArithmeticFusedOuterComparison ArithmeticFusedOuterCompareRows ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticModelCarrier
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticQuoteOutputSyntax ArithmeticTypedSourcePackets.
Module ArithmeticFusedHigherNormalRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation work N r n U t v:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ (worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [r;Zero;n;t;U;v]).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition cost N q n x:=let d:=sum [n;x] in sum [syntax_bound N;normal_bound N;q 2;ArithmeticPolynomialWorkerScope.capacity d;ArithmeticFusedDomainQuotation.capacity d].
Lemma cost_ren N q n x f:rn f (cost N q n x)=cost (rename_parameters f N)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f x).
Proof. unfold cost;rewrite ArithmeticFusedOuterComparison.sum_ren;cbn [map];rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;unfold sum;cbn [fold_right rename_term];reflexivity. Qed.
Definition data N q rank n U t v x:=And (conditions N)(And (frm q)(And (nf N n U)(And (nf N (Succ n)t)(And (nf N n x)(And (sub q t U x)(work N rank n U t v)))))).
Lemma data_ren N q rank n U t v x f:rename_formula f (data N q rank n U t v x)=data (rename_parameters f N)(ArithmeticParallelPassObservation.ren f q)(rn f rank)(rn f n)(rn f U)(rn f t)(rn f v)(rn f x).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,ArithmeticParallelPassObservation.frame_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Section Chosen.
Variables (G:list formula) (N:parameters)(q:nat->term)(rank n U t v x R F T E:term).
Let w:=cost N q n x. Let P:=ArithmeticTypedModelSyntax.instance w R F T E. Let d:=sum [n;x].
Context (sources:derives G (data N q rank n U t v x))(m:derives G (ArithmeticTypedModelSyntax.point w R F T E)).
Let mp:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m.
Local Ltac select:=unfold w,cost;ArithmeticFusedZeroSelection.pick.
Local Ltac syntax:=eapply transitive with (t:=w);[select|apply ArithmeticTypedModelSyntax.syntax_cover].
Local Ltac normal:=eapply transitive with (t:=w);[select|apply ArithmeticTypedModelSyntax.normal_cover].
Definition finish:derives G (Eq x v).
Proof.
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes N P)) by (apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field sources|apply and_intro;
 [apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[syntax|normal]]]).
 assert (frame:derives G (frm q)) by (field sources).
 assert (rx:derives G (ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) Substitute [Zero;U;t;x])) by
 (eapply (ArithmeticModelCarrier.original_fact G (q 2)(syntax_bound P)(q 1)(syntax_table P));[syntax|exact (and_left _ _ _ frame)|exact (original_model _ _ mp)|field sources]).
 eapply (ArithmeticFusedOuterCompareRows.open_quote G P n x);[|].
 - eapply (ArithmeticFusedDomainQuotation.quote G P d);[exact mp|syntax|normal|unfold d;ArithmeticFusedZeroSelection.pick|unfold d;ArithmeticFusedZeroSelection.pick|].
   eapply (ArithmeticTypedSourceTransfer.auxiliary G N P ArithmeticNormalizedProgram.Normal);[exact inc|field sources].
 - intros J f move h read. pose proof (move _ sources) as s0;rewrite data_ren in s0.
   pose proof (move _ mp) as m0;rewrite conditions_rename in m0. pose proof (move _ rx) as r0;rewrite ArithmeticCheckerFacts.fact_rename in r0.
   eapply (ArithmeticFusedHigherReadback.identify J (rename_parameters f P)(rename_parameters f N)(rn f rank)(rn f n)(rn f U)(rn f t)(rn f v)(rn f x)(rn f x)h).
   unfold ArithmeticFusedHigherReadback.input;repeat first [exact m0|field s0|exact r0|exact read|apply and_intro].
Defined.
End Chosen.
Definition same G N q rank n U t v x (s:derives G (data N q rank n U t v x)):derives G (Eq x v).
Proof. eapply (ArithmeticFusedZeroModelChoice.typed G (cost N q n x));intros J f move R F T E m price;rewrite cost_ren in m.
 pose proof (move _ s) as s0;rewrite data_ren in s0. exact (finish _ _ _ _ _ _ _ _ _ _ _ _ _ s0 m). Defined.
End ArithmeticFusedHigherNormalRaw.
Print Assumptions ArithmeticFusedHigherNormalRaw.same.
