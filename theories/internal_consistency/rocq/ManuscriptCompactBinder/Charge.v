(** Account for a retained binder using a single visit counter. A source
    proof, full subject and classifier incur one square; each written
    telescope extension incurs two original pairs. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftPolynomial ArithmeticTermTowerBounds
 ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticCallBounds ArithmeticExponentLaws.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptRoundPropagation Require Room.
From ManuscriptOperandWeakening Require Install Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G t b:=(derives G(Le t b)).
Definition fields n D E C j c u B g:=[Succ n;ext D C;ext E j;sq c;u;B;g].
Lemma extension G z l D C (d:le G D(Budget.price z l))(c:le G C(Budget.price z l)):
 le G(ext D C)(Budget.price z(Succ l)).
Proof.
 apply(Budget.next _ _ _ 14 _ ltac:(lia)),(Budget.pair_layer _ _ _ 7).
 - eapply transitive;[apply Budget.atom_fits|apply(Budget.layer_le _ _ _ 0 7);lia].
 - apply(Budget.pair_layer _ _ _ 0);assumption.
Qed.
Lemma square G z l c (d:le G c(Budget.price z l)):le G(sq c)(Budget.price z(Succ l)).
Proof. apply(Budget.next _ _ _ 1 _ ltac:(lia));exact(Double.product _ _ _ _ d d). Qed.
Theorem advance G W R z l n D E C j c s A g u B (raw:derives G(model W R(Succ W)))
 (subject:derives G(fact R(Succ W)Shift[Zero;s;u]))(classifier:derives G(fact R(Succ W)Shift[Zero;A;B]))
 (paid:Install.fit G(Budget.price z l)[n;D;E;c;s;A;g;C;j]):
 Install.fit G (Budget.price z(Succ l))(fields n D E C j c u B g).
Proof.
 unfold fields;repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
 - eapply (Budget.next _ _ _ 7 _ ltac:(lia)).
   eapply transitive;[apply ArithmeticPairDeductions.left_bound with(y:=n)|].
   apply(Budget.pair_layer _ _ _ 0);apply paid;cbn;auto.
 - apply extension;apply paid;cbn;tauto.
 - apply extension;apply paid;cbn;tauto.
 - apply square,paid;cbn;tauto.
 - eapply transitive;[exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw subject)|apply square,paid;cbn;tauto].
 - eapply transitive;[exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw classifier)|apply square,paid;cbn;tauto].
 - apply(Budget.next _ _ _ 0 _ ltac:(lia)),paid;cbn;tauto.
Qed.
Theorem at_slot G v z l (seed:le G z(it 688 v))(depth:le G l z):
 (le G(it 512(Budget.price z l))(Room.raw v)*
  le G(it 512(Budget.price z l))(Room.six v)*
  le G(it 30(Budget.price z l))(Room.marks v))%type.
Proof.
 pose(fit:=transitive _ _ _ _(Budget.limit G z l depth)
   (transitive _ _ _ _(Budget.fixed_height G z)(ArithmeticTermTowerBounds.monotone 80 _ _ _ seed))).
 repeat split;eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact fit| |apply ArithmeticTermTowerBounds.monotone;exact fit| |apply ArithmeticTermTowerBounds.monotone;exact fit|];
 unfold Room.raw,Room.six,Room.marks;rewrite <-!ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
(** The deletion credit covers the entire 1088-level payload. Using the
    credit itself as the compact field bound overdraws the 1280-level raw slot. *)
Theorem credit_overdraws G v d (payload:le G(it 1088 v)(Double.ceiling d)):
 le G(Succ(Room.raw v))(it 512(Double.ceiling d)).
Proof.
 eapply transitive;[|exact(ArithmeticTermTowerBounds.monotone 512 _ _ _ payload)].
 rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply ArithmeticExponentLaws.lower|].
 change(le G(it 1281 v)(it(512+1088)v));apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions advance.
Print Assumptions at_slot.
Print Assumptions credit_overdraws.
