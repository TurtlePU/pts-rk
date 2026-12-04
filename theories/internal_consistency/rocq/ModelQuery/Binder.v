From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Ports Layout.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation tr := (trename fsucc).

Definition represents w p d (r:term(dim w)):=forall j(f:move w j)e rho,
 length rho=d -> proves j(cap j 1 e)->Syntax.layout j e rho->
 proves j(iff(inc j(trename(ren f)r)e)(direct(bank j)p rho)).
Lemma later {w j} (f:move w j) p d r (valid:represents w p d r):
 represents j p d(trename(ren f)r).
Proof. intros k g e rho size fit env;rewrite sq;apply valid;assumption. Qed.
Lemma at_here w p d r (valid:represents w p d r)e rho (size:length rho=d)(fit:proves w(cap w 1 e))(env:Syntax.layout w e rho):
 proves w(iff(inc w r e)(direct(bank w)p rho)).
Proof.
 pose proof(valid w (World.id w) e rho size fit env)as h;
 rewrite Moves.term_id in h by reflexivity;exact h.
Qed.
Lemma fit_move {w j}(f:move w j)i t (fit:proves w(cap w i t)):
 proves j(cap j i(trename(ren f)t)).
Proof. rewrite <-cap_ren;apply transport,fit. Qed.
Lemma box_ren {w j}(f:move w j)a e :
 frename(ren f)(box w a e)=box j(trename(ren f)a)(trename(ren f)e).
Proof.
 unfold box,uenv;apply Cut.template_ren;regs.
Qed.
Lemma forward w p d a e rho (cv:proves w(literal w certificate))
 (rep:represents w p (S d)a)(width:room w (S d))(size:length rho=d)
 (ee:proves w(cap w 1 e))(lo:Syntax.layout w e rho):
 proves w(implication(box w a e)(direct(bank w)(every p)rho)).
Proof.
 apply implication_intro,universal_intro,implication_intro.
 pose(bs:=box w a e). pose(w0:=World.push w bs).
 pose(bx:=cap(up w0)0 v0). pose(j:=World.extend w0 bx).
 assert(incl:Moves.include(ctx w)(ctx j)fsucc) by (intros A ha;right;apply in_map;now right).
 pose(f:=M w j fsucc incl (fun _=>eq_refl)).
 pose(rho':=map tr rho).
 change(proves j(direct(bank j)p(v0::rho'))).
 assert(bb:proves j(box j(tr a)(tr e))).
 { change(proves j(box j(trename(ren f)a)(trename(ren f)e)));rewrite <-(box_ren f a e);apply hypothesis;right;left;reflexivity. }
 assert(bxx:proves j(cap j 0 v0)) by apply here_rule.
 apply(child j (tr e) v0 _ (keep f _ cv) (fit_move f _ _ ee) bxx).
 intros k g z zz upd.
 rewrite direct_ren with(v:=bank k) by apply fields.
 pose(old:=layout_move g _ _ (layout_move f _ _ lo)).
 pose(range:=room_move g _ (room_move f _ width)).
 assert(extended:Syntax.layout k z(trename(ren g)v0::map(trename(ren g))rho')).
 { apply(raised k _ _ z _ (keep g _ (keep f _ cv))
      (fit_move g _ _ (fit_move f _ _ ee)) (fit_move g _ _ bxx) zz upd old).
   unfold rho';rewrite !length_map,size;exact range. }
 pose proof(later f _ _ _ rep) as jr.
 pose proof(jr k g z (trename(ren g)v0::map(trename(ren g))rho') ltac:(cbn [length];unfold rho';now rewrite !length_map,size) zz extended)as eqn.
 eapply implication_elim;[exact(lhs eqn)|].
 pose proof(transport g _ bb)as bk;rewrite box_ren in bk.
 exact(box_get k _ _ _ z bk (fit_move g _ _ bxx) zz upd).
Qed.
Lemma reverse w p d a e rho (cv:proves w(literal w certificate))
 (rep:represents w p (S d)a)(width:room w (S d))(size:length rho=d)
 (ee:proves w(cap w 1 e))(lo:Syntax.layout w e rho):
 proves w(implication(direct(bank w)(every p)rho)(box w a e)).
Proof.
 apply implication_intro. pose(A:=direct(bank w)(every p)rho).
 pose(j:=World.push w A).
 change(proves j(box j a e)).
 apply box_intro;intros k g x z xx zz upd.
 assert(incl:Moves.include(ctx w)(ctx k)(ren g)) by (intros u hu;apply(World.incl g);now right).
 pose(f:=M w k (ren g) incl (fields g)).
 pose(old:=layout_move f _ _ lo).
 assert(extended:Syntax.layout k z(x::map(trename(ren f))rho)).
 { apply(raised k _ _ z _ (keep f _ cv)(fit_move f _ _ ee) xx zz upd old).
   rewrite length_map,size;apply(room_move f),width. }
 pose proof(rep k f z (x::map(trename(ren f))rho) ltac:(cbn [length];now rewrite length_map,size) zz extended)as eqn.
 eapply implication_elim;[exact(rhs eqn)|]. apply(all_at k p _ x);[|exact xx].
 pose proof(hypothesis _ _ _ (World.incl g A (or_introl eq_refl)))as oldAll.
 unfold A in oldAll;rewrite direct_ren with(v:=bank k) in oldAll by apply (fields f);exact oldAll.
Qed.
