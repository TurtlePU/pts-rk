(** Pay the signed-substitution machine in the existing deletion bank.
    The two raw donors survive allocation. Window.funded's temporary
    trace table is local to the proof of the numerical resource projections. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptSignedSubstitution Require Window Allocate Frame.
From ManuscriptDeletionWalk Require Import Invariant Services Abstraction.
From ManuscriptDeletionConversion Require Case Hidden.
From ManuscriptErasureLifting Require Donor.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)). Local Abbreviation sf:=ManuscriptSignedSubstitution.Frame.setup.
Definition donors(p:env)v P S i:=match i with 26=>Window.compact v|27=>P|28=>Window.calls v|29=>S|30=>v|_=>p i end.
Lemma prefix p v P S i(i0:i<26):donors p v P S i=p i.
Proof. unfold donors;do 26(destruct i as [|i];[reflexivity|]);lia. Qed.
Definition fees(p:env)v:=And(Le(p 0)v)(And(Le(p 3)v)(And(Le(it 1280 v)(p 12))
 (And(Le(it 1536 v)(p 14))(And(Le(Window.leaves v)(p 20))
 (And(Le(Workspace.price(p 20))(p 23))(Le(Workspace.price(it 32(p 20)))(p 14))))))).
Lemma fees_ren p v f:rename_formula f(fees p v)=fees(act f p)(rn f v).
Proof. unfold fees,Window.leaves,Window.calls,Workspace.price;cbn[rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition ready(p:env):=And(sf(Case.machine p))(Le(it 290(p 28))(p 12)).
Theorem allocate G p v Z(env:derives G(fixed p))(six:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (pay:derives G(fees p v))
 (use:forall J f,moves G J f->forall P S,derives J(ready(donors(act f p)(rn f v)P S))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocate.services G v(it 1536 v));intros J f m P S D compact cuts ticket.
 pose(pp:=act f p);pose(t:=rn f v).
 pose proof(m _ env)as R;rewrite fixed_ren in R.
 pose proof(m _ six)as M;rewrite model_ren in M. pose proof(m _ pay)as F;rewrite fees_ren in F.
 pose(b:=raw_banks _ pp R).
 pose(e:=Window.params t(pp 0)(pp 1)(pp 3)(pp 2)P S(pp 12)(pp 13)(pp 14)(pp 15)(it 1536 t)D t Zero).
 rewrite ArithmeticTermTowerBounds.iterate_rename in ticket.
 pose(old:=Window.funded J t(pp 0)(pp 1)(pp 3)(pp 2)P S(pp 12)(pp 13)(pp 14)(pp 15)(it 1536 t)D t Zero
  (model_at b 0 ltac:(simpl;auto))M compact cuts(model_at b 10 ltac:(simpl;tauto))(receiver J pp 0 _ eq_refl R)ticket
  ltac:(part F)ltac:(part F)(reflexive _ _)(zero _ _)ltac:(part F)ltac:(part F)(reflexive _ _)).
 apply(use J f m P S),and_intro.
 2:{ change(derives J(Le(it 290(it 832 t))(pp 12)));rewrite <-ArithmeticTermTowerBounds.iterate_add.
     eapply transitive;[|exact(ltac:(part F):derives J(Le(it 1280 t)(pp 12)))];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 apply Window.assemble;intro i.
 pose(orig:=ManuscriptSignedSubstitution.Frame.get J e i old).
 destruct i;first[exact orig|exact(receiver _ pp 3 _ eq_refl R)|part F|apply zero].
Qed.
Print Assumptions allocate.

Lemma ready_sub p:subst_formula p(ready Var)=ready p.
Proof. unfold ready;cbn[subst_formula];rewrite ManuscriptSignedSubstitution.Frame.setup_sub,ArithmeticTermTowerBounds.iterate_subst.
 unfold sf,ManuscriptSignedSubstitution.Frame.setup,ManuscriptSignedSubstitution.Frame.resources,
  ManuscriptSignedSubstitution.Frame.collect;reflexivity. Qed.
Lemma ready_ren p f:rename_formula f(ready p)=ready(act f p).
Proof. rewrite <-ready_sub,ArithmeticFormulaActions.rename_subst_formula,ready_sub;reflexivity. Qed.
(** The residual site input is the full operand's six erasure with its two
    bounds. In particular there is no classifier cut in the service. *)
Definition live G p w z:Type:=
 (derives G(ErasureFunctionViews.erases(p 14)(p 15)(w 1)(w 5)z) *
  derives G(Le(w 5)(ManuscriptSignedSubstitution.Frame.domain(Case.machine p))) *
  derives G(Le z(ManuscriptSignedSubstitution.Frame.credit(Case.machine p)(w 1))))%type.
Definition operand S:=forall G p a w Z,derives G(subst_formula p S)->derives G(ready p)->Case.packet G p a w->
 (forall J f,moves G J f->forall z,live J(act f p)(act f w)z->derives J(rename_formula f Z))->derives G Z.
Lemma charge G (pp aa ww:env) z (F:derives G(ready pp))(D:Case.packet G pp aa ww)
 (active:live G pp ww z):Hidden.charged G pp ww z.
Proof.
 destruct active as [[code size] erased].
 pose(s:=and_left _ _ _ F). pose(max:=and_right _ _ _ F).
 destruct D as [[[env req] sub] bounds].
 assert(N:derives G(Eq(aa 0)(Succ(ww 1))))by(part (and_left _ _ _ req)).
 pose(n0:=left_equality _ _ _ _ N(Workspace.field _ _ _ _ _ 0(sub 0 _ _ eq_refl))).
 pose(n:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ n0)
  (ManuscriptSignedSubstitution.Frame.get _ (Case.machine pp) Frame.old_domain s)).
 assert(width:derives G(Le(Donor.width(Add(ww 1)(pp 28)))(pp 12))).
 { eapply transitive;[apply Donor.width_height|]. eapply transitive;[|exact max].
   change(derives G(Le(it 288(Add(ww 1)(pp 28)))(it (288+2)(pp 28)))).
   rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,
    ArithmeticTermTowerBounds.sum_bound;first[exact n|apply reflexive]. }
 exact(s,code,size,erased,width).
Qed.
Theorem deduct S (active:operand S):Rules.branch(Walk.setup(And(ready Var)S))conversion.
Proof.
 apply Hidden.deduct;intros G p a w Z models D use.
 change(derives G(And(subst_formula p(ready Var))(subst_formula p S)))in models.
 pose proof(and_left _ _ _ models)as frame;rewrite ready_sub in frame.
 eapply(active G p a w Z (and_right _ _ _ models)frame D);intros J f m z [[code size] erased].
 pose(pp:=act f p);pose(ww:=act f w);pose(aa:=act f a).
 pose proof(m _ frame)as F;rewrite ready_ren in F.
 exact(use J f m z (charge _ _ _ _ _ F (Case.move _ _ _ _ _ _ m D)(code,size,erased))).
Qed.
Print Assumptions deduct.
