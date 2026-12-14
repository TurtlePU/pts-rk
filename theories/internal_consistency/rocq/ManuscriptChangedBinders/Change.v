From Stdlib Require Import List Lia PeanoNat.
From SourceInduction Require OriginalPackets.
From ManuscriptChangedBinders Require Typed Images Witness Funding Window.
From ManuscriptChangedDomain Require Guards Height.
From ManuscriptMeasuredRebase Require Public Insertion Converted Splice.
From ManuscriptFormationOperator Require Side Tiles.
From ManuscriptFundedBoard Require Three.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticAdditionOrder
 ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation B:=Funding.source.
Local Abbreviation mid:=Funding.middle.
Local Abbreviation px:=Workspace.price.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Definition payment G p q cap:=(le G(Height.insert p q)cap*le G(Height.variable p p)cap*le G(Height.cut p p q)cap)%type.
Lemma slots G r ps i k p q (a:nth_error ps i=Some p)(b:nth_error ps k=Some q):payment G p q(Window.window r ps).
Proof. exact(Window.funds _ _ _ _ _ _ _ _ _ a b(reflexive _ _)(reflexive _ _)). Qed.
Lemma price G p q cap hd h (pay:payment G p q cap)(dc:le G hd p)(bc:le G h q):
 (le G(Height.insert hd h)cap*le G(Height.variable hd p)cap*le G(Height.cut hd p h)cap)%type.
Proof.
 pose(s:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ dc).
 pose(i:=ArithmeticAdditionOrder.monotone G _ _ _ _ s bc).
 pose(v:=ArithmeticSuccessorDeductions.successor_monotone _ _ _
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (ArithmeticAdditionOrder.monotone G _ _ _ _ s(reflexive G p)))).
 destruct pay as [[a b] c].
 exact((transitive _ _ _ _ i a,transitive _ _ _ _ v b),transitive _ _ _ _ (Splice.mono _ _ _ _ _ _ _ s v i)c).
Qed.
Record input G z R (v:env) p q cap x t:Type:=Input {
 raw:derives G(model(B z)R(Succ(B z))); guards:Guards.source G(B z)R v;
 physical:derives G(row(B z)R Tree[p;Typed.edge v]); pay:payment G p q cap; clock:le G cap z;
 small:forall i,i<14->le G(v i)z;
 subject:derives G(row(B z)R Scope[Succ(v 2);x]); classifier:derives G(row(B z)R Scope[Succ(v 2);t]);
 sx:le G x(px z);st:le G t(px z)
}.
Lemma inner_ren v right x t f:rn f(Typed.inner v right x t)=Typed.inner(act f v)right(rn f x)(rn f t).
Proof. unfold Typed.inner;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;destruct right;reflexivity. Qed.
Lemma decl_ren v right f:rn f(Typed.declaration v right)=Typed.declaration(act f v)right.
Proof. unfold Typed.declaration;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;destruct right;reflexivity. Qed.
Lemma move G J f z R v p q cap x t(m:mv G J f)(D:input G z R v p q cap x t):
 input J(rn f z)(rn f R)(act f v)(rn f p)(rn f q)(rn f cap)(rn f x)(rn f t).
Proof.
 destruct D as [src gd tree [[a b] c] ch sm xs ts xf tf].
 pose(guards:=Typed.guards_move _ _ _ _ _ _ m gd);rewrite Funding.source_ren in guards.
 refine(Input _ _ _ _ _ _ _ _ _ _ guards _ ((m _ a,m _ b),m _ c)(m _ ch)(fun i hi=>m _ (sm i hi)) _ _ _ _).
 - pose proof(m _ src)as r;rewrite model_rename,Funding.source_ren in r;exact r.
 - pose proof(m _ tree)as r;unfold Typed.edge in r.
   rewrite fact_rename in r;cbn [map rename_term]in r;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename,Funding.source_ren in r;exact r.
 - pose proof(m _ xs)as r;rewrite fact_rename in r;cbn [map rename_term]in r;rewrite Funding.source_ren in r;exact r.
 - pose proof(m _ ts)as r;rewrite fact_rename in r;cbn [map rename_term]in r;rewrite Funding.source_ren in r;exact r.
 - pose proof(m _ xf)as r;cbn [rename_formula]in r;unfold px in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - pose proof(m _ tf)as r;cbn [rename_formula]in r;unfold px in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
Qed.
Definition result z v cap x t:=Side.saved(mid z)(Typed.inner v true x t)cap.
Lemma moved z v cap x t f:rename_formula f(result z v cap x t)=result(rn f z)(act f v)(rn f cap)(rn f x)(rn f t).
Proof. unfold result;rewrite Side.moved,Funding.middle_ren,inner_ren;reflexivity. Qed.
Definition witnesses z R H v p q x t c h cd hd k l:=
 Witness.three(B z)R H(Typed.declaration v false)(Typed.declaration v true)(Typed.inner v false x t)p q c h cd hd k l.
Lemma w_ren z R H v p q x t c h cd hd k l f:rename_formula f(witnesses z R H v p q x t c h cd hd k l)=
 witnesses(rn f z)(rn f R)(rn f H)(act f v)(rn f p)(rn f q)(rn f x)(rn f t)(rn f c)(rn f h)(rn f cd)(rn f hd)(rn f k)(rn f l).
Proof. unfold witnesses,Witness.three;cbn [rename_formula];rewrite !Witness.moved,Funding.source_ren,!decl_ren,inner_ren;reflexivity. Qed.
Definition visible(v:env)i:=if Nat.ltb i 14 then v i else Zero.
Lemma visible_fit G z v (bounds:forall i,i<14->le G(v i)z):Workspace.small G(visible v)z.
Proof. intro i;unfold visible;destruct(Nat.ltb i 14)eqn:cmp;[apply bounds,Nat.ltb_lt,cmp|apply zero]. Qed.
Lemma selected G z R H S v p q cap x t c h cd hd k l A1 C1 x1 t1 dd
 (D:input G z R v p q cap x t)(md:derives G(Depth.model(B z)H))(dst:derives G(model(px(B z))S(Succ(px(B z)))))
 (ws:derives G(witnesses z R H v p q x t c h cd hd k l))
 (ss:derives G(Images.acts(B z)R(v 2)(v 4)(v 5)x t A1 C1 x1 t1 dd)):
 derives G(result z v cap x t).
Proof.
 destruct D as [src gd dom pay capfit sm xs ts xf tf].
 pose(small:=visible_fit _ _ _ sm).
 pose(rm:=ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G z).
 pose(num:=Guards.alpha _ _ _ _ gd).
 assert(sco:derives G(row(B z)R Scope[v 2;U(v 10)])).
 { eapply(ArithmeticScopeConstructors.leaf G false _ _ _ _ _ src num(eq_reflexivity _ _));eapply transitive;[|exact rm];exact(Workspace.pay G(invoke Scope[Var 2;U(Var 10)])(visible v)z ltac:(vm_compute;lia)small). }
 assert(sh:derives G(row(B z)R Shift[Zero;U(v 10);U(v 10)])).
 { eapply(ArithmeticShiftConstructors.copy G false _ _ _ _ _ src num(eq_reflexivity _ _));eapply transitive;[|exact rm];exact(Workspace.pay G(invoke Shift[Zero;U(Var 10);U(Var 10)])(visible v)z ltac:(vm_compute;lia)small). }
 pose(inputs:=Typed.install _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src md dst gd dom xs ts sco sh ws ss).
 pose(dc:=and_right _ _ _(and_right _ _ _(and_left _ _ _(and_right _ _ _ ws)))).
 pose(bc:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ws)))).
 destruct(price _ _ _ _ _ _ pay dc bc)as [[bf vf] total].
 eapply(Side.grow _ _ _ _ _ _ (reflexive _ _)total).
 exact(Public.from_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inputs bf vf total(Funding.boards _ _ _ capfit)).
Qed.

Lemma images G z R H S v p q cap x t c h cd hd k l
 (D:input G z R v p q cap x t)(md:derives G(Depth.model(B z)H))(dst:derives G(model(px(B z))S(Succ(px(B z)))))
 (ws:derives G(witnesses z R H v p q x t c h cd hd k l)):derives G(result z v cap x t).
Proof.
 pose(s:=small _ _ _ _ _ _ _ _ _ D);pose(src:=raw _ _ _ _ _ _ _ _ _ D);pose(gd:=guards _ _ _ _ _ _ _ _ _ D).
 pose(inc:=ArithmeticTermTowerBounds.increasing 256 G z).
 assert(room:le G(px(px z))(B z)).
 { unfold px;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply reflexive. }
 pose(nn:=transitive _ _ _ _ (s 2 ltac:(lia))inc).
 pose(sn:=Workspace.pay G(Succ(Var 2))(visible v)z ltac:(vm_compute;lia)(visible_fit _ _ _ s)).
 pose(one:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(v 2))).
 pose(select:=Images.select G(B z)R).
 pose(dom:=select (v 2)Zero(v 4)(px z)src room nn(transitive _ _ _ _ (s 4 ltac:(lia))inc)(zero _ _)(Guards.dom _ _ _ _ gd)).
 pose(decl:=select (v 2)Zero(v 5)(px z)src room nn(transitive _ _ _ _ (s 5 ltac:(lia))inc)(zero _ _)(Guards.dom' _ _ _ _ gd)).
 pose(left:=select (Succ(v 2))(Succ Zero)x(px z)src room sn(sx _ _ _ _ _ _ _ _ _ D)one(subject _ _ _ _ _ _ _ _ _ D)).
 pose(right:=select (Succ(v 2))(Succ Zero)t(px z)src room sn(st _ _ _ _ _ _ _ _ _ D)one(classifier _ _ _ _ _ _ _ _ _ D)).
 eapply(Images.open_all _ _ _ _ _ _ _ _ _ _ src room sn(and_intro _ _ _ dom decl)(and_intro _ _ _ left right)).
 intros J f m A1 C1 x1 t1 dd act0;rewrite moved.
 pose proof(m _ ws)as proof0;rewrite w_ren in proof0.
 pose proof(m _ md)as height;rewrite Depth.model_ren,Funding.source_ren in height.
 pose proof(m _ dst)as new;rewrite model_rename in new;unfold px in new;rewrite ArithmeticTermTowerBounds.iterate_rename,Funding.source_ren in new.
 rewrite Funding.source_ren in act0.
 exact(selected J (rn f z)(rn f R)(rn f H)(rn f S)(act f v)(rn f p)(rn f q)(rn f cap)(rn f x)(rn f t)(rn f c)(rn f h)(rn f cd)(rn f hd)(rn f k)(rn f l) A1 C1 x1 t1 dd
  (move _ _ _ _ _ _ _ _ _ _ _ m D)height new proof0 act0).
Qed.

From ManuscriptMeasuredBinder Require Bank.
From ManuscriptFormationHeight Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Definition pack G z R H j cap:=derives G(MeasuredRow.pack(B z)R(B z)H j cap).
Lemma at_depth G z R H S v p q cap x t
 (D:input G z R v p q cap x t)(md:derives G(Depth.model(B z)H))(dst:derives G(model(px(B z))S(Succ(px(B z)))))
 (left:derives G(Side.saved z(Typed.declaration v false)p))(right:derives G(Side.saved z(Typed.declaration v true)p))
 (body:pack G z R H(Typed.inner v false x t)q):derives G(result z v cap x t).
Proof.
 pose(inc:=ArithmeticTermTowerBounds.increasing 512 G z).
 pose(common:=fun j c (old:derives G(Side.saved z j c))=>Bank.common G(B z)R H j c (raw _ _ _ _ _ _ _ _ _ D)md
   (Side.grow _ _ _ _ _ _ inc(reflexive _ _)old)).
 eapply(Witness.at_packs _ _ _ _ _ _ _ _ _ _ (common _ _ left)(common _ _ right)body).
 intros J f m c h cd hd k l proof0;rewrite moved.
 rewrite Funding.source_ren,!decl_ren,inner_ren in proof0.
 pose proof(m _ md)as height;rewrite Depth.model_ren,Funding.source_ren in height.
 pose proof(m _ dst)as new;rewrite model_rename in new;unfold px in new;rewrite ArithmeticTermTowerBounds.iterate_rename,Funding.source_ren in new.
 exact(images _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ m D)height new proof0).
Qed.
Definition literal G W F z v x t q:=
 (derives G(model W F(Succ W))*le G W z*derives G(row W F Tree[q;Typed.inner v false x t]))%type.
Lemma physical_pack G W F z R H v x t q (old:literal G W F z v x t q)
 (src:derives G(model(B z)R(Succ(B z))))(md:derives G(Depth.model(B z)H)):pack G z R H(Typed.inner v false x t)q.
Proof.
 destruct old as [[M inc] tree].
 pose(room:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G W z inc)
  (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G z)).
 exact(MeasuredRow.put _ _ _ _ _ _ _ q q
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 G z))M src tree)
  (Original.from_tree _ _ _ _ _ _ _ M md room tree)(reflexive _ _)).
Qed.

Theorem run G z R v p q cap x t W F (D:input G z R v p q cap x t)
 (left:derives G(Side.saved z(Typed.declaration v false)p))(right:derives G(Side.saved z(Typed.declaration v true)p))
 (body:(derives G(Side.saved z(Typed.inner v false x t)q)+literal G W F z v x t q)%type):derives G(result z v cap x t).
Proof.
 eapply(Three.open_tables G(px(B z))(B z)Zero).
 intros J f m S H K tables;rewrite moved.
 pose(new:=and_left _ _ _ tables);pose(height:=and_left _ _ _(and_right _ _ _ tables)).
 unfold px in new;rewrite ArithmeticTermTowerBounds.iterate_rename,Funding.source_ren in new. rewrite Funding.source_ren in height.
 pose(E:=move _ _ _ _ _ _ _ _ _ _ _ m D).
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Side.moved,decl_ren in l,r.
 apply(at_depth _ _ _ _ _ _ _ _ _ _ _ E height new l r).
 destruct body as [saved|[[M inc] tr]].
 - pose proof(m _ saved)as b;rewrite Side.moved,inner_ren in b.
   exact(Bank.common _ _ _ _ _ _ (raw _ _ _ _ _ _ _ _ _ E)height
    (Side.grow _ _ _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)(reflexive _ _)b)).
 - pose proof(m _ M)as src;rewrite model_rename in src.
   pose proof(m _ tr)as tree;rewrite fact_rename in tree;cbn [map rename_term]in tree;rewrite inner_ren in tree.
   exact(physical_pack _ _ _ _ _ _ _ _ _ _ ((src,m _ inc),tree)(raw _ _ _ _ _ _ _ _ _ E)height).
Qed.
Theorem from_saved G z R v p q cap x t (D:input G z R v p q cap x t)
 (left:derives G(Side.saved z(Typed.declaration v false)p))(right:derives G(Side.saved z(Typed.declaration v true)p))
 (body:derives G(Side.saved z(Typed.inner v false x t)q)):derives G(result z v cap x t).
Proof. exact(run _ _ _ _ _ _ _ _ _ Zero Zero D left right(inl body)). Qed.
Theorem from_tree G z R v p q cap x t W F (D:input G z R v p q cap x t)
 (left:derives G(Side.saved z(Typed.declaration v false)p))(right:derives G(Side.saved z(Typed.declaration v true)p))
 (src:derives G(model W F(Succ W)))(inc:le G W z)(tree:derives G(row W F Tree[q;Typed.inner v false x t])):
 derives G(result z v cap x t).
Proof. exact(run _ _ _ _ _ _ _ _ _ W F D left right(inr((src,inc),tree))). Qed.
Print Assumptions from_saved.
Print Assumptions from_tree.
