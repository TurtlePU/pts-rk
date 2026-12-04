(** Dependent substitution at the full and label wires chosen by a physical
    pass. The physical cut oracle can be independent of all typing tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticEquality ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptReachSetup Require Standalone.
From ManuscriptReachRaw Require Endpoint.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachSubstitution Require Dependent Inputs Output.
From ManuscriptReachPacket Require Packet Rows.
From ManuscriptHitDeletion Require Receipt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cut:=Computation.cut.
Definition bound W V L:=Endpoint.width V W L.
Definition mid W V L:=Output.mid(bound W V L)V L.
Lemma amount_ren U V L f:rn f(Output.mid U V L)=Output.mid(rn f U)(rn f V)(rn f L).
Proof. unfold Output.mid,Standalone.middle,Standalone.base;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma bound_ren W V L f:rn f(bound W V L)=bound(rn f W)(rn f V)(rn f L).
Proof. unfold bound,Endpoint.width,ManuscriptReachRaw.Cuts.width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma mid_ren W V L f:rn f(mid W V L)=mid(rn f W)(rn f V)(rn f L).
Proof. unfold mid;rewrite amount_ren,bound_ren;reflexivity. Qed.
Lemma next_rows G m a x y C R H K S q f g
 (old:derives G(Rows.contents m(act g(Inputs.output(act f a)x y C))R H K S q)):
 derives G(Rows.contents m(Inputs.output(act (fun i=>g(f i))a)(rn g x)(rn g y)(rn g C))R H K S q).
Proof.
 unfold Rows.contents,Rows.bank,Rows.cuts,Rows.output,Inputs.output,Layout.data,mapped in old |- *;
 cbn [nth] in old |- *; repeat rewrite rename_term_comp in old;exact old.
Qed.
Lemma read G U V L a Z (got:derives G(Output.result U V L a))
 (use:forall J f,mv G J f->forall x y C R H K S q,
 Receipt.result J(rn f U)(Output.mid(rn f U)(rn f V)(rn f L))(act f a)x y C R H K S q->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Output.open_outputs _ _ _ _ _ _ got);intros J f m x y C cap_x cap_y cap_C packet.
 eapply(Packet.use _ _ _ _ packet);intros I g l R H K S q fee_r fee_h fee_k fee_s fee_q rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)
  (rn g x)(rn g y)(rn g C)R H K S q).
 rewrite <-(rename_term_comp U g f),<-(rename_term_comp V g f),<-(rename_term_comp L g f),
  <-(amount_ren (rn f U)(rn f V)(rn f L)g).
 apply Receipt.open_rows;[exact(l _ cap_x)|exact(l _ cap_y)|exact(l _ cap_C)|
 exact fee_r|exact fee_h|exact fee_k|exact fee_s|exact(next_rows _ _ _ _ _ _ _ _ _ _ _ _ _ rows)].
Qed.
Definition at_wires G W V L a x y C R H K S q:=
 Receipt.result G(bound W V L)(mid W V L)a x y C R H K S q.
Lemma cut_ren W R z t x f:rename_formula f(cut W R z t x)=cut(rn f W)(rn f R)(rn f z)(rn f t)(rn f x).
Proof. unfold cut;rewrite fact_rename;reflexivity. Qed.
Theorem from_cuts G W R V H L K a U P x y Z
 (input:derives G(Inputs.assumptions W R V H L K a))(physical:derives G(model U P(Succ U)))
 (subject:derives G(cut U P(a 11)(a 6)x))(marks:derives G(cut U P(a 12)(a 7)y))
 (use:forall J f,mv G J f->forall R' H' K' S q C,
 at_wires J(rn f W)(rn f V)(rn f L)(act f a)(rn f x)(rn f y)C R' H' K' S q->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(read G (bound W V L) V L a Z (Dependent.construct _ _ _ _ _ _ _ _ input)).
 intros J f m s h C R' H' K' S q result.
 rewrite bound_ren in result.
 pose proof(m _ physical)as raw;rewrite model_rename in raw.
 pose proof(m _ subject)as left;pose proof(m _ marks)as right;rewrite cut_ren in left,right.
 apply(use J f m R' H' K' S q C).
 exact(Receipt.pin_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ result raw left right).
Qed.
Theorem from_three G W R V H L K a U P x y F D C Z
 (input:derives G(Inputs.assumptions W R V H L K a))(physical:derives G(model U P(Succ U)))
 (subject:derives G(cut U P(a 11)(a 6)x))(marks:derives G(cut U P(a 12)(a 7)y))
 (family_model:derives G(model F D(Succ F)))(family:derives G(cut F D(a 11)(a 8)C))
 (use:forall J f,mv G J f->forall R' H' K' S q,
 at_wires J(rn f W)(rn f V)(rn f L)(act f a)(rn f x)(rn f y)(rn f C)R' H' K' S q->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(from_cuts _ _ _ _ _ _ _ _ _ _ _ _ _ input physical subject marks).
 intros J f m R' H' K' S q B result.
 pose proof(m _ family_model)as raw;rewrite model_rename in raw.
 pose proof(m _ family)as cls;rewrite cut_ren in cls.
 apply(use J f m R' H' K' S q).
 eapply Receipt.pin_classifier;[exact result|exact raw|exact cls].
Qed.
Print Assumptions from_cuts.
Print Assumptions from_three.
