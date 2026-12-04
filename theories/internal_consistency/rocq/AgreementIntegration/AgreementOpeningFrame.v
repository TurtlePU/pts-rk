(** Fixed receivers for shifting the projected abstraction and applying it
    to the fresh variable. The first four shift registers are exactly the
    output six table and original table of the Church projection. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticModelCarrier.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedShift Require ShiftFrame.
From AgreementIntegration Require Import AgreementApplicationResult AgreementApplicationBudget AgreementProjectedRows
 AgreementProductView AgreementSymbolicProjection AgreementSelectorPath AgreementOpenAbstraction AgreementCodomainJoin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition scheme (p q:nat->term)i:=match i with 0=>p 11|1=>p 12|2=>p 6|3=>p 7|S(S(S(S j)))=>q j end.
Record opening G p q:Type:={
 shift_setup:derives G(ShiftFrame.setup(scheme p q));
 opening_raw:derives G(model(q 8)(q 9)(Succ(q 8)));
 shifted_copy:derives G(TypingProgram.model(q 6)(q 9)(Succ(q 8))(q 10));
 application:derives G(TypingProgram.model(q 11)(q 9)(Succ(q 8))(q 12));
 output:derives G(TypingProgram.model(q 13)(q 9)(Succ(q 8))(q 14));
 raw_room:derives G(Le(q 4)(q 8));
 beta_room:derives G(Le(p 9)(q 11));
 shifted_room:derives G(Le(q 6)(q 11));
 graft_raw:derives G(Le(Workspace.price(Add(q 6)fresh))(q 8));
 graft_six:derives G(Le(receiver(capacity(Workspace.price(Add(q 6)fresh))(q 6)))(q 11));
 compose_room:derives G(Le(tier 3(q 11))(q 13))
}.
Definition move_opening G J f p q (mv:moves G J f)(o:opening G p q):opening J(acted f p)(acted f q).
Proof.
 destruct o as [shift raw cp app out or br sr gr gs cr];constructor.
 - pose proof(mv _ shift)as s;rewrite ShiftFrame.setup_ren in s;exact s.
 - pose proof(mv _ raw)as r;rewrite model_rename in r;exact r.
 - pose proof(mv _ cp)as c;rewrite model_ren in c;exact c.
 - pose proof(mv _ app)as a;rewrite model_ren in a;exact a.
 - pose proof(mv _ out)as b;rewrite model_ren in b;exact b.
 - exact(mv _ or).
 - exact(mv _ br).
 - exact(mv _ sr).
 - pose proof(mv _ gr)as g;cbn [rename_formula] in g;rewrite price_ren in g;exact g.
 - pose proof(mv _ gs)as g;cbn [rename_formula] in g;rewrite receiver_ren,cap_ren,price_ren in g;exact g.
 - pose proof(mv _ cr)as c;cbn [rename_formula] in c;rewrite tier_ren in c;exact c.
Qed.
Definition body_join G p q n a b c d A B C D L U v w (h:supply G p)(o:opening G p q)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (shifted:derives G(witness(q 6)(q 7)(Succ n)(v 12)(w 12))):
 derives G(witness(q 13)(q 14)(Succ n)(v 10)(w 10)).
Proof.
 pose(F:=shift_setup _ _ _ o).
 exact(codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h left right _ _ _ _ _ _ _ _ _ _ _
 (ShiftFrame.target_raw _ _ F)(ShiftFrame.target_six _ _ F)shifted (opening_raw _ _ _ o)(shifted_copy _ _ _ o)(application _ _ _ o)(output _ _ _ o)
 (raw_room _ _ _ o)(transitive _ _ _ _ (ShiftFrame.old_final _ _ F)(raw_room _ _ _ o))(beta_room _ _ _ o)(shifted_room _ _ _ o)
 (graft_raw _ _ _ o)(graft_six _ _ _ o)(compose_room _ _ _ o)).
Qed.
Print Assumptions body_join.
