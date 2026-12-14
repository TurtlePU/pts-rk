(** Pay the Church constructor from the actual parent digit and the two
    anchored child tickets. Only the two parent tag fields enter the base. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedBinders Require Ticket Receiver.
From ManuscriptAnnotatedEquality Require Clock Fold Query.
From ManuscriptSignedApplication Require History.
From ManuscriptAnnotatedHandlers Require Turn.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require Storage RuleStorage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require AgreementProductView.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation er:=ErasureFunctionViews.erases.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Lemma components G i j A B base (bound:le G(prod i j A B)base):(le G A base * le G B base)%type.
Proof.
 pose(first:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticBinaryConstructors.first_bound G StructuralCodes.TPi _ B))bound).
 split;[eapply transitive;[|exact first]|eapply transitive;[|exact bound]];
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
Qed.

Lemma store G W R V H z i j n A A' B B' L U x y s t ep eb base
 (old:derives G(raw W R))(src:derives G(six V H W R))(rw:le G z W)(sw:le G z V)
 (depth:le G(Succ n)base)(lf:le G(prod i j A B)base)(rf:le G(prod i j A' B')base)
 (base_fee:le G(it 7104 base)z)
 (lc:derives G(er V H n(prod i j A B)L))(rc:derives G(er V H n(prod i j A' B')U))
 (dom:derives G(Ticket.rows V H z n A A' x y ep))(body:derives G(Ticket.rows V H z(Succ n)B B' s t eb)):
 derives G(Evidence.packet V H z n(prod i j A B)(prod i j A' B')).
Proof.
 pose(b:=Add(Add base ep)eb).
 pose(l:=ArithmeticAdditionCancellation.extend_right G(Add base ep)eb).
 pose(base0:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G base ep)l).
 pose(e0:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left G base ep)l).
 pose(b0:=ArithmeticDigitBounds.extend_left G(Add base ep)eb).
 destruct(components _ _ _ _ _ _ lf)as [aa bb];destruct(components _ _ _ _ _ _ rf)as [aa' bb'].
 eapply(Receiver.write G W R V H z i j n A A' B B' L U x y s t ep eb b old src lc rc
   (and_left _ _ _ dom)(and_left _ _ _ body)(transitive _ _ _ _ depth base0)).
 - intros [|[|[|[|[|[|[|[|tail]]]]]]]] idx;try lia;cbn [nth];
   first[exact e0|exact b0|eapply transitive;[first[exact aa|exact aa'|exact bb|exact bb'|exact lf|exact rf]|exact base0]].
 - apply(History.sum G 7100 (Add base ep)eb z).
   + apply(History.sum G 7102 base ep z);[exact base_fee|].
     exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 7104 Ticket.room ltac:(vm_compute;lia) G ep)(and_right _ _ _ dom)).
   + exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 7102 Ticket.room ltac:(vm_compute;lia) G eb)(and_right _ _ _ body)).
 - exact rw.
 - exact sw.
Qed.

Local Ltac carry m h :=
 let v:=fresh in pose proof(m _ h)as v;clear h;rename v into h;
 first[rewrite Ticket.moved in h|rewrite Ticket.rows_ren in h|rewrite Evidence.moved in h|
       rewrite model_rename in h|rewrite TypingViews.model_ren in h|rewrite ErasureFunctionViews.erases_ren in h|rewrite fact_rename in h;cbn [map rename_term]in h|
       cbn [rename_formula]in h];
 try rewrite !AgreementProductView.product_ren in h;
 try rewrite ArithmeticTermTowerBounds.iterate_rename in h.
Local Ltac next seen m:=
 rewrite Evidence.moved,!AgreementProductView.product_ren;
 repeat match goal with h:derives ?I _|-_=>constr_eq seen I;carry m h end.

Theorem run G W R V H z i j n A A' B B' base
 (old:derives G(raw W R))(src:derives G(six V H W R))(rw:le G z W)(sw:le G z V)
 (depth:le G(Succ n)base)(lf:le G(prod i j A B)base)(rf:le G(prod i j A' B')base)
 (base_fee:le G(it 7104 base)z)
 (lc:derives G(Evidence.packet V H z n(prod i j A B)(prod i j A B)))
 (rc:derives G(Evidence.packet V H z n(prod i j A' B')(prod i j A' B')))
 (dom:derives G(Ticket.packet V H z n A A'))(body:derives G(Ticket.packet V H z(Succ n) B B')):
 derives G(Evidence.packet V H z n(prod i j A B)(prod i j A' B')).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ lc);intros J f m l l' dl left;clear lc.
 pose(L:=and_left _ _ _ left);clearbody L;clear left.
 next G m.
 eapply(Evidence.read _ _ _ _ _ _ _ _ rc);intros I g u r r' dr right;clear rc.
 pose(R0:=and_left _ _ _ right);clearbody R0;clear right.
 next J u.
 eapply(Ticket.read _ _ _ _ _ _ _ _ dom);intros K k v x y ep data;clear dom.
 next I v.
 eapply(Ticket.read _ _ _ _ _ _ _ _ body);intros M p h s t eb family;clear body.
 next K h.
 eapply(store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old src rw sw depth lf rf base_fee L R0 data family).
Qed.
Print Assumptions run.
