(** Physical recursive calls of a zero-count pass on matched constructors. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows PassFunction LinkFunction RawViews.
From ManuscriptPassLabels Require ZeroPass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Definition stable P H d s h:=pass P H d s h s h Zero.
Lemma stable_ren P H d s h f:rename_formula f(stable P H d s h)=stable(rn f P)(rn f H)(rn f d)(rn f s)(rn f h).
Proof. unfold stable,pass;rewrite fact_rename;reflexivity. Qed.
Lemma identify G P W R H d s h x y c (M:derives G(table P W R H))
 (row:derives G(pass P H d s h x y c))(z:derives G(Eq c Zero)):derives G(stable P H d s h).
Proof. pose(out:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ M row z).
 eapply(ArithmeticFactTransport.transport _ _ _ _ [d;s;h;x;y;c]);[|exact row].
 repeat split;first[apply eq_reflexivity|exact(and_left _ _ _ out)|exact(and_right _ _ _ out)|exact z|exact tt].
Qed.
Definition view (application:bool) P H d A s m h:=
 if application then And(stable P H d A m)(And(stable P H d s h)(link P H d A m s h(ap A s)(ap m h)Zero))
 else stable P H d s h.
Definition tag (application:bool):=if application then TApp else TLam.
Lemma parts G application P W R H d A s m h (M:derives G(table P W R H))
 (row:derives G(stable P H d(binary(tag application) A s)(binary(tag application)m h))):
 derives G(view application P H d A s m h).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M row).
 intros k ok op J f a move E guard rec orig.
 pose proof(move _ M)as md;rewrite PassRows.table_ren in md.
 pose proof(E 1)as F;pose proof(E 2)as L;cbn [pass_args nth]in F,L;rewrite ArithmeticBinaryConstructors.binary_rename in F,L.
 destruct(PassFunction.dormant k)eqn:sleep.
 - apply false_elim.
   pose(b:=fun i=>nth i[Zero;rn f A;rn f s;rn f m;rn f h]Zero).
   destruct application;[exact(PassFunction.dormant_clash J a k b app (valid_permitted _ ok)sleep(or_intror eq_refl) F L)|
   exact(PassFunction.dormant_clash J a k b lambda (valid_permitted _ ok)sleep(or_introl eq_refl) F L)].
 - destruct(PassFunction.active_kind k op sleep)as [->| ->];destruct application.
   1,4:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact F];discriminate.
   + unfold view;rewrite stable_ren.
     pose(body:=change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ F)
      (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ L)(rec 0 _ _ eq_refl)).
     exact(identify _ _ _ _ _ _ _ _ _ _ _ md body(E 5)).
   + pose(left:=change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ F)
      (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ L)(rec 0 _ _ eq_refl)).
     pose(right:=change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ F)
      (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ L)(rec 1 _ _ eq_refl)).
     pose(outer:=ZeroPass.sum_zero _ _ _ (E 5));pose(inner:=ZeroPass.sum_zero _ _ _ (and_right _ _ _ outer)).
     pose(zl:=and_right _ _ _ inner);pose(zr:=and_left _ _ _ inner).
     unfold view;cbn [rename_formula];rewrite !stable_ren.
     apply and_intro;[exact(identify _ _ _ _ _ _ _ _ _ _ _ md left zl)|apply and_intro;[exact(identify _ _ _ _ _ _ _ _ _ _ _ md right zr)|]].
     pose(l:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ md left zl);pose(r:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ md right zr).
     unfold link;rewrite fact_rename.
     eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 5;a 6;a 8;a 9;a 11;a 12;a 13]);[|exact(rec 2 _ _ eq_refl)].
     exact(E 0,(and_left _ _ _ l,(and_right _ _ _ l,(and_left _ _ _ r,(and_right _ _ _ r,(E 3,(E 4,(and_left _ _ _ outer,tt)))))))).
Qed.
Print Assumptions parts.
