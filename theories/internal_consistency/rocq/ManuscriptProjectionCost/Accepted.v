(** Allocate all projection scratch internally and return the four Code rows
    and two compact signed certificates in the actual receiving six table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementProjectedRows AgreementRebase.
From ManuscriptUntaggedEquality Require OpeningModels.
From ManuscriptRoundPropagation Require Room.
From ManuscriptProjectionCost Require Packet Endpoint Receiver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Section Projection.
Variables (G:list formula)(O S W F n a b c d A B C D L U e z:term).
Context (old:derives G(model W F(Succ W)))(src:derives G(TypingProgram.model O F(Succ W)S))
 (depth:derives G(Le n z))(ec:derives G(Le e z))(lp:derives G(Le(prod a b A B)z))(rp:derives G(Le(prod c d C D)z))
 (lo:derives G(erases O S n(prod a b A B)L))(hi:derives G(erases O S n(prod c d C D)U))(tree:derives G(signed O S n e L U)).
Theorem fields T R V H (raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (room:derives G(Le(it 374 z)T))(fund:derives G(Le(it 36 T)V)):
 derives G(Packet.fields V H V H(it 219 z)n A B C D).
Proof.
 eapply(OpeningModels.for_comparison G (Add O W));intros J f p q mv s w proj opening _.
 pose proof(mv _ old)as o;rewrite model_rename in o.
 pose proof(mv _ src)as h;rewrite model_ren in h.
 assert(copy:forall op xs,derives J(fact(rn f S)(Succ(rn f O))op xs)->derives J(fact(p 1)(Succ(p 0))op xs)).
 { intros op xs edge;eapply(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ o(original _ _ proj));[rewrite w;apply ArithmeticDigitBounds.extend_left|
 exact h|exact(source _ _ proj)|rewrite s;apply ArithmeticAdditionCancellation.extend_right|exact edge]. }
 rewrite Packet.fields_ren,ArithmeticTermTowerBounds.iterate_rename.
 refine(Endpoint.fields J p q (rn f n)(rn f a)(rn f b)(rn f c)(rn f d)(rn f A)(rn f B)(rn f C)(rn f D)
 (rn f L)(rn f U)(rn f e)(rn f z)(rn f T)(rn f R)(rn f V)(rn f H) proj opening _ _ _ _ (mv _ depth)(mv _ ec) _ _ _ _ _).
 - pose proof(mv _ raw)as r;rewrite model_rename in r;exact r.
 - pose proof(mv _ six)as k;rewrite model_ren in k;exact k.
 - pose proof(mv _ room)as x;cbn [rename_formula]in x;rewrite ArithmeticTermTowerBounds.iterate_rename in x;exact x.
 - pose proof(mv _ fund)as x;cbn [rename_formula]in x;rewrite ArithmeticTermTowerBounds.iterate_rename in x;exact x.
 - pose proof(mv _ lp)as x;cbn [rename_formula]in x;rewrite product_ren in x;exact x.
 - pose proof(mv _ rp)as x;cbn [rename_formula]in x;rewrite product_ren in x;exact x.
 - pose proof(mv _ lo)as x;rewrite erases_ren,product_ren in x;exact(copy _ _ x).
 - pose proof(mv _ hi)as x;rewrite erases_ren,product_ren in x;exact(copy _ _ x).
 - pose proof(mv _ tree)as x;rewrite signed_ren in x;exact(copy _ _ x).
Qed.
Theorem at_slot v R H (fit:derives G(Le z(it 906 v)))
 (raw:derives G(model(Room.raw v)R(Succ(Room.raw v))))(six:derives G(TypingProgram.model(Room.six v)R(Succ(Room.raw v))H)):
 derives G(Packet.fields(Room.six v)H(Room.six v)H(it 219 z)n A B C D).
Proof. exact(fields _ _ _ _ raw six(Receiver.standard_raw _ _ _ fit)(Receiver.standard_six _ _)). Qed.
Theorem processed v R H (fit:derives G(Le z(it 1312 v)))
 (raw:derives G(model(Receiver.late_raw v)R(Succ(Receiver.late_raw v))))
 (six:derives G(TypingProgram.model(Receiver.late_six v)R(Succ(Receiver.late_raw v))H)):
 derives G(Packet.fields(Receiver.late_six v)H(Receiver.late_six v)H(it 219 z)n A B C D).
Proof. exact(fields _ _ _ _ raw six(Receiver.processed_raw _ _ _ fit)(Receiver.processed_six _ _)). Qed.
End Projection.
Print Assumptions fields.
Print Assumptions at_slot.
Print Assumptions processed.
