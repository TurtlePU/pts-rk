(** A fired row in the pass table exposes the actual two substitutions in
    the original service table. This inversion requires no spare capacity. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallArguments.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows LinkFunction BetaRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma fired G V W R H d A b tag m u v x y
 (M:derives G(table V W R H))
 (P:derives G(link V H d (binary TLam A b)(binary TLam tag m) u v x y (Succ Zero))):
 derives G(BetaRows.outputs W R u b v m x y).
Proof.
 eapply(inspect G V W R H Children _ _ M P);intros k ok op J f a mv E C I original.
 destruct (PassRows.same k (compare hit)) as [->|ne].
 - pose proof(E 1)as ef;pose proof(E 2)as em.
   cbn [project link_args nth] in ef,em;rewrite ArithmeticBinaryConstructors.binary_rename in ef,em.
   unfold BetaRows.outputs;cbn [rename_formula];rewrite !BetaRows.raw_ren.
   apply and_intro.
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Zero;a 6;a 2;a 11]);[|exact(original 3 _ _ eq_refl)].
     split;[apply eq_reflexivity|split;[exact(E 3)|split;[exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ef)|split;[exact(E 5)|exact tt]]]].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Zero;a 7;a 5;a 12]);[|exact(original 4 _ _ eq_refl)].
     split;[apply eq_reflexivity|split;[exact(E 4)|split;[exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ em)|split;[exact(E 6)|exact tt]]]].
 - assert(stay:kept k=true)by(destruct k;try reflexivity;destruct k;try reflexivity;contradiction).
   destruct(kept_character k a op stay)as [_ [_ flag]].
   pose proof(E 7)as edge;rewrite flag in edge;apply false_elim.
   exact(imp_elim _ _ _ (arithmetic J _ (successor_nonzero Zero)) (symmetry _ _ _ edge)).
Qed.
