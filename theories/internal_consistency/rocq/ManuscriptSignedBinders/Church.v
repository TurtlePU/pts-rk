(** Inspect both actual erase_pi rows. Their recursive erasures identify
    the endpoints of both child paths, and their rank numerals determine
    the two common Church markers. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRetag Require Product.
From ManuscriptFinalConv Require Evidence.
From ManuscriptUntaggedEquality Require StageAllocation StagePrices ProductShell.
From AgreementIntegration Require AgreementProductView.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunction ErasureFunctionCompare ErasureFunctionViews.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureShift Require DigitRoom.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation params:=StageAllocation.params.
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation church:=TypingProgram.pi_code.
Local Abbreviation er:=ErasureFunctionViews.erases.
Local Abbreviation view:=AgreementProductView.product_view.
Local Abbreviation sc W R n s:=(fact R(Succ W)Scope[n;s]).

Lemma bank_move G J f z R H P K (m:mv G J f)(F:ProductShell.supply G(params z R H P K)):
 ProductShell.supply J(params(rn f z)(rn f R)(act f H)(rn f P)(act f K)).
Proof.
 destruct(ProductShell.move_supply _ _ _ _ m F);constructor;
 unfold act,params in *;cbn [nth] in *;rewrite ?ArithmeticTermTowerBounds.iterate_rename in *;assumption.
Qed.
Lemma rows_ren V H cap n A B x y ep f:rename_formula f(Evidence.rows V H cap n A B x y ep)=
 Evidence.rows(rn f V)(rn f H)(rn f cap)(rn f n)(rn f A)(rn f B)(rn f x)(rn f y)(rn f ep).
Proof. unfold Evidence.rows;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.

Section Node.
Context (G:list formula)(z R:term)(H:env)(P:term)(K:env)(n i j A A' B B':term) (p:=params z R H P K)(bank:ProductShell.supply G p).
Let raw:=ProductShell.raw_model _ _ bank.
Let six:=ProductShell.old_model _ _ bank.
Local Arguments AgreementProductView.whole {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.domain_row {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.codomain_row {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.domain_rank {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.codomain_rank {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.domain_high {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.codomain_high {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.shifted_domain {G V R m H n a b A B L v}.
Local Arguments AgreementProductView.shifted_codomain {G V R m H n a b A B L v}.
Lemma at_views (l r:env) L U x y s t ep eb
 (lv:view G(p 0)(p 3)(Succ(p 2))(p 1)n i j A B L l)
 (rv:view G(p 0)(p 3)(Succ(p 2))(p 1)n i j A' B' U r)
 (dl:derives G(sc(p 2)(p 3)n L))(dr:derives G(sc(p 2)(p 3)n U))
 (dom:derives G(Evidence.rows(p 0)(p 1)ep n A A' x y ep))
 (bod:derives G(Evidence.rows(p 0)(p 1)eb(Succ n)B B' s t eb)):
 derives G(Evidence.packet(p 15)(p 16)(p 15)n(prod i j A B)(prod i j A' B')).
Proof.
 pose(unique:=ErasureFunction.unique G(p 2)(p 0)(p 3)(p 1)).
 pose(dx:=unique n n A x(l 9)six raw(and_left _ _ _ dom)(AgreementProductView.domain_row lv)).
 pose(dy:=unique n n A' y(r 9)six raw(and_left _ _ _(and_right _ _ _ dom))(AgreementProductView.domain_row rv)).
 pose(bs:=unique(Succ n)(Succ n)B s(l 10)six raw(and_left _ _ _ bod)(AgreementProductView.codomain_row lv)).
 pose(bt:=unique(Succ n)(Succ n)B' t(r 10)six raw(and_left _ _ _(and_right _ _ _ bod))(AgreementProductView.codomain_row rv)).
 pose(hi:=ErasureFunctionCompare.high_equal G _ _ _ _ _ _ _ _ raw(eq_reflexivity G i)
 (AgreementProductView.domain_rank lv)(AgreementProductView.domain_rank rv)
 (AgreementProductView.domain_high lv)(AgreementProductView.domain_high rv)).
 pose(hj:=ErasureFunctionCompare.high_equal G _ _ _ _ _ _ _ _ raw(eq_reflexivity G j)
 (AgreementProductView.codomain_rank lv)(AgreementProductView.codomain_rank rv)
 (AgreementProductView.codomain_high lv)(AgreementProductView.codomain_high rv)).
 assert(new:derives G(Eq(church(l 7)(l 8)(r 11)(r 12))U)).
 { eapply ArithmeticEquality.transitivity;[|exact(AgreementProductView.whole rv)].
   apply ErasureFunctionCompare.tuple_equal;first[apply eq_reflexivity|apply ErasureFunctionCompare.sort_equal;assumption]. }
 pose(inv:=fun a b (p:derives G(Eq a b))=>ArithmeticEquality.symmetry _ _ _ p).
 pose(lift:=fun a b (p:derives G(Eq a b))=>ArithmeticBinaryConstructors.binary_equal G StructuralCodes.TLam
  TypingProgram.dummy a TypingProgram.dummy b(eq_reflexivity _ _)p).
 eapply(Product.from_rows G z R H P K n i j (l 5)(l 6)(l 7)(l 8)bank
  (AgreementProductView.domain_rank lv)(AgreementProductView.codomain_rank lv)
  (AgreementProductView.domain_high lv)(AgreementProductView.codomain_high lv)
  A A' B B' x y s t (l 11)(r 11)(l 12)(r 12) ep eb ep eb dom bod).
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(inv _ _ dx)|apply eq_reflexivity|exact(AgreementProductView.shifted_domain lv)].
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(inv _ _ dy)|apply eq_reflexivity|exact(AgreementProductView.shifted_domain rv)].
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(lift _ _ (inv _ _ bs))|apply eq_reflexivity|exact(AgreementProductView.shifted_codomain lv)].
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(lift _ _ (inv _ _ bt))|apply eq_reflexivity|exact(AgreementProductView.shifted_codomain rv)].
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(inv _ _ (AgreementProductView.whole lv))dl).
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(inv _ _ new)dr).
Qed.
End Node.
Print Assumptions at_views.

Lemma scope G z R H n t y
 (six:derives G(TypingProgram.model z R(Succ(it 512 z))H))
 (raw:derives G(model(it 512 z)R(Succ(it 512 z))))(code:derives G(er z H n t y)):
 derives G(sc(it 512 z)R n y).
Proof.
 exact(Scope.scope _ _ _ _ _ _ _ six raw raw(reflexive _ _)
  (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G z)
  (transitive _ _ _ _ (DigitRoom.room G z)(ArithmeticTermTowerBounds.height_monotone 7 512 ltac:(lia) G z))
  n t y code).
Qed.

Theorem at_codes G z R H P K n i j A A' B B' L U x y s t ep eb
 (p:=params z R H P K)(bank:ProductShell.supply G p)
 (lc:derives G(er z(H 0)n(prod i j A B)L))(rc:derives G(er z(H 0)n(prod i j A' B')U))
 (dom:derives G(Evidence.rows z(H 0)ep n A A' x y ep))
 (bod:derives G(Evidence.rows z(H 0)eb(Succ n)B B' s t eb)):
 derives G(Evidence.packet(p 15)(p 16)(p 15)n(prod i j A B)(prod i j A' B')).
Proof.
 pose(M:=ProductShell.old_model _ _ bank). pose(O:=ProductShell.raw_model _ _ bank).
 pose(sl:=scope _ _ _ _ _ _ _ M O lc). pose(sr:=scope _ _ _ _ _ _ _ M O rc).
 eapply(AgreementProductView.open_product _ _ _ _ _ _ _ _ _ _ _ _ M lc).
 intros J f l m lv.
 pose(B1:=bank_move _ _ _ _ _ _ _ _ m bank).
 pose proof(m _ rc)as rc1;rewrite ErasureFunctionViews.erases_ren,AgreementProductView.product_ren in rc1.
 eapply(AgreementProductView.open_product _ _ _ _ _ _ _ _ _ _ _ _ (ProductShell.old_model _ _ B1)rc1).
 intros I g r u rv.
 pose(B2:=bank_move _ _ _ _ _ _ _ _ u B1).
 pose(lv2:=AgreementProductView.move_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ u lv).
 unfold p,params,act in lv2|-*;cbn [nth]in lv2|-*.
 change (rn g(rn f(Succ(it 512 z))))with(Succ(rn g(rn f(it 512 z))))in lv2.
 rewrite !ArithmeticTermTowerBounds.iterate_rename in lv2.
 rewrite !Evidence.moved,!AgreementProductView.product_ren,!ArithmeticTermTowerBounds.iterate_rename.
 eapply(at_views _ _ _ _ _ _ _ _ _ _ _ _ _ B2 _ _ _ _ _ _ _ _ _ _ lv2 rv).
 - pose proof(u _ (m _ sl))as v;rewrite !fact_rename in v;cbn [map rn]in v;
   rewrite !ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - pose proof(u _ (m _ sr))as v;rewrite !fact_rename in v;cbn [map rn]in v;
   rewrite !ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - pose proof(m _ dom)as v;rewrite rows_ren in v;pose proof(u _ v)as h;rewrite rows_ren in h;exact h.
 - pose proof(m _ bod)as v;rewrite rows_ren in v;pose proof(u _ v)as h;rewrite rows_ren in h;exact h.
Qed.
Print Assumptions at_codes.
