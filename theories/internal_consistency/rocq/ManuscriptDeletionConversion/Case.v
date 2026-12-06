(** Conversion in Walk.run. Its one recursive call changes only the
    classifier of the request. The hidden classifier is a physical field. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticFusedSymbolicVectorClock
 ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasureLifting Require Donor.
From ManuscriptPaidConversion Require OperandScope.
From ManuscriptSignedSubstitution Require Frame Operand Answer.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Child Abstraction Walk.
From ManuscriptDeletionConversion Require Import Assemble Renew.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
(** Extra parameters 26..30 name the compact scope and cut donors and
    the operand budget. The trace uses a zero operand key for the equality. *)
Definition machine(p:env)i:=nth i[p 0;p 1;p 3;p 2;p 26;p 27;p 28;p 29;p 12;p 13;p 14;p 15;
 p 23;p 24;p 20;Zero;p 30]Zero.
Definition packet G p a w:Type:=
 (derives G(fixed p)*derives G(inputs p(coords conversion a)w)*
 premises G(p 1)(Succ(p 0))(recursive_rows conversion a)*
 (forall i,i<16->derives G(Le(w i)(p 25))))%type.
Lemma move G J p a w f (m:moves G J f)(D:packet G p a w):packet J(act f p)(act f a)(act f w).
Proof.
 destruct D as [[[env P] rows] fit];repeat split.
 - pose proof(m _ env)as E;rewrite fixed_ren in E;exact E.
 - pose proof(m _ P)as i;unfold inputs in i;cbn[rename_formula]in i;rewrite request_ren,credit_ren in i.
   unfold inputs,request,sizes,credit,frame,cut,mapped in i|-*;repeat rewrite head_ren in i by(cbn;auto 8);exact i.
 - intros [|[|[|[|j]]]] op xs hit;cbn in hit;try(destruct j;discriminate);injection hit as <- <-;
   first[exact(ltac:(pose proof(m _ (rows 0 _ _ eq_refl))as z;rewrite fact_rename in z;exact z))|
   exact(ltac:(pose proof(m _ (rows 1 _ _ eq_refl))as z;rewrite fact_rename in z;exact z))|
   exact(ltac:(pose proof(m _ (rows 2 _ _ eq_refl))as z;rewrite fact_rename in z;exact z))|
   exact(ltac:(pose proof(m _ (rows 3 _ _ eq_refl))as z;rewrite fact_rename in z;exact z))].
 - intros;apply(m _ (fit _ H)).
Qed.
Definition entry G p a w C z:Type:=
 (derives G(ManuscriptSignedSubstitution.Frame.setup(machine p))*
  derives G(cut p w(w 5)(a 3)C)*derives G(Le C(p 20))*
  derives G(erases(p 14)(p 15)(w 1)(w 5)z)*
  derives G(Le(OperandScope.price(Add(w 1)z))(p 26))*
  derives G(Le z(ManuscriptSignedSubstitution.Frame.credit(machine p)(w 1)))*
  derives G(Le(Donor.width(Add(w 1)C))(p 12))*
  derives G(Le(Donor.width(Add(w 1)(w 13)))(p 12)))%type.
Definition access S:=forall G p a w Z,derives G(subst_formula p S)->packet G p a w->
 (forall J f,moves G J f->forall C z,entry J(act f p)(act f a)(act f w)C z->derives J(rename_formula f Z))->derives G Z.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma prepare G p a w C (D:packet G p a w)
 (hidden:derives G(cut p w(w 5)(a 3)C))(small:derives G(Le C(p 20))):
 (derives G(request p(child a)(args w C)) *
  (forall i,i<14->i<>9->derives G(Le(args w C i)(p 25))))%type.
Proof.
 destruct D as [[[env par] children] bounds]. pose(req:=and_left _ _ _ par).
 pose(sz:=and_left _ _ _ req).
 pose(prior:=LabelViews.conversion G(p 18)(p 19)(a 3)(a 4)(a 5)(a 6)(w 10)
   (receiver _ p 2 _ eq_refl env)ltac:(part req)).
 split.
 - apply and_intro;[apply and_intro;[part sz|apply and_intro;[part sz|apply and_intro;[part sz|exact small]]]|].
   apply and_intro;[part req|apply and_intro;[part req|apply and_intro;[part req|apply and_intro;[part req|]]]].
   apply and_intro;[exact prior|apply and_intro;[part req|apply and_intro;[part req|exact hidden]]].
 - intros i hi neq;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];
   first[apply zero|apply bounds;lia|exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 hidden)(receiver _ p 12 _ eq_refl env))|lia].
Qed.
Lemma recurse G p a w C (D:packet G p a w)(I:derives G(goal p(child a)))
 (hidden:derives G(cut p w(w 5)(a 3)C))(small:derives G(Le C(p 20))):
 derives G(answer p(child a)(args w C)).
Proof.
 destruct(prepare _ _ _ _ _ D hidden small)as [req fit].
 destruct D as [[[env par] children] bounds].
 eapply(Child.field G p(coords conversion a)w(child a)(args w C)CConversion[a 3;a 4;a 5;a 6]2 env
  (and_right _ _ _ par)eq_refl eq_refl(ArithmeticPairSquaring.lower _ _)I).
 - exact req.
 - apply eq_reflexivity.
 - exact fit.
Qed.
Definition output p a w:=answer p(coords conversion a)w.
Lemma out_ren p a w f:rename_formula f(output p a w)=output(act f p)(act f a)(act f w).
Proof. unfold output;rewrite answer_ren;unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);reflexivity. Qed.
Lemma child_ren p a w C q f:rename_formula f(Invariant.rows p(child a)(args w C)q)=
 Invariant.rows(act f p)(child(act f a))(args(act f w)(rn f C))(rn f q).
Proof. unfold Invariant.rows;cbn[rename_formula];rewrite Result.pair_ren;unfold ManuscriptPassCertificateCost.Rewrite.row;rewrite fact_rename;reflexivity. Qed.
Lemma ih_ren G J p a f(m:moves G J f)(I:derives G(goal p(child a))):derives J(goal(act f p)(child(act f a))).
Proof. pose proof(m _ I)as z;unfold goal in z;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in z.
 eapply(eq_rect _ (derives J)z _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;reflexivity.
Qed.
Lemma subanswer_ren p a w C f:rename_formula f(answer p(child a)(args w C))=
 answer(act f p)(child(act f a))(args(act f w)(rn f C)).
Proof. rewrite answer_ren;reflexivity. Qed.

Lemma install G p a w C x y r (D:packet G p a w)(small:derives G(Le C(p 20)))
 (call:derives G(answer p(child a)(args w C)))
 (ex:derives G(Le x(p 12)))(ey:derives G(Le y(p 12)))
 (lx:derives G(erases(p 14)(p 15)(w 1)C x))(ry:derives G(erases(p 14)(p 15)(w 1)(w 13)y))
 (eqn:derives G(fact(p 15)(Succ(p 14))Tree[w 1;r;x;y]))
 (trace:derives G(ManuscriptPassCertificateCost.Rewrite.row(p 23)(p 24)(p 20)Zero(a 6)r)):derives G(output p a w).
Proof.
 eapply(Child.open_answer _ _ _ _ _ call);intros J f m q typed;rewrite out_ren.
 destruct(move _ _ _ _ _ _ m D)as [[[env P] old] fit].
 pose proof(m _ lx)as l;pose proof(m _ ry)as h;rewrite erases_ren in l,h.
 pose proof(m _ eqn)as s;rewrite fact_rename in s.
 pose proof(m _ trace)as tr;unfold ManuscriptPassCertificateCost.Rewrite.row in tr;rewrite fact_rename in tr.
 pose(room:=receiver _ _ 7 _ eq_refl env).
 exact(Assemble.post J(act f p)(act f a)(act f w)(rn f C)q(rn f r)(rn f x)(rn f y)
   env P fit(m _ small)(transitive _ _ _ _ (m _ ex)room)(transitive _ _ _ _ (m _ ey)room)l h s tr typed).
Qed.

Lemma from_answer G p a w C z(D:packet G p a w)(site:entry G p a w C z)(call:derives G(answer p(child a)(args w C))):
 derives G(output p a w).
Proof.
 destruct site as [[[[[[[fund hidden] small] op] fee] size] payl] payr].
 destruct D as [[[env par] old] fit].
 pose(req:=and_left _ _ _ par).
 assert(n:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 assert(kn:derives G(Le(w 2)(w 1)))by(part req).
 assert(rc:derives G(cut p w(w 5)(a 4)(w 13)))by(part req).
 pose(b:=raw_banks _ p env). pose(raw:=model_at b 10 ltac:(simpl;tauto)).
 pose(source:=model_at b 0 ltac:(simpl;auto)).
 pose(six:=receiver _ p 0 _ eq_refl env).
 pose(inc:=transitive _ _ _ _ (sz _ _ b)(zw _ _ b)).
 pose(e:=machine p).
 pose(copy:=fun xs=>AgreementRebase.store G (p 3)(p 2)(p 0)(p 1)(p 12)(p 13)(p 14)(p 15) Code xs
  source raw inc(ManuscriptSignedSubstitution.Frame.get _ e ManuscriptSignedSubstitution.Frame.six0 fund)six(receiver _ p 10 _ eq_refl env)).
 pose(l:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ n (eq_reflexivity _ _) (copy _ (old 1 _ _ eq_refl))).
 pose(r:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ n (eq_reflexivity _ _) (copy _ (old 2 _ _ eq_refl))).
 pose(s:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ n(eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)(old 3 _ _ eq_refl)).
 pose(sc:=OperandScope.recover G (p 14)(p 15)(p 12)(p 13)(w 1)(w 5)z(p 26)(p 27)raw six op(Operand.donor G e fund)fee).
 pose(active:=and_intro _ _ _ kn(and_intro _ _ _ sc size)).
 pose(room:=transitive _ _ _ _ (receiver _ p 7 _ eq_refl env)(transitive _ _ _ _
   (ArithmeticTermTowerBounds.increasing 256 G(p 22))(receiver _ p 4 _ eq_refl env))).
 eapply(Renew.fields G e (w 1)(w 2)(w 5)z(a 3)(a 4)C(w 13)(a 9)(a 10)(a 6)_ fund active s op l r hidden rc
   payl(transitive _ _ _ _ payl room)payr(transitive _ _ _ _ payr room)).
 intros J f m x y key ex ey lx ry row tr;rewrite out_ren.
 pose proof(m _ call)as prev;rewrite subanswer_ren in prev.
 eapply(install J(act f p)(act f a)(act f w)(rn f C)x y key (move G J p a w f m (env,par,old,fit))
   (m _ small)prev ex ey lx ry row tr).
Qed.

Lemma at_site G p a w C z(D:packet G p a w)(site:entry G p a w C z)(IH:derives G(goal p(child a))):
 derives G(output p a w).
Proof.
 apply(from_answer _ _ _ _ _ _ D site).
 destruct site as [[[[[[[fund hidden] small] op] fee] size] payl] payr].
 exact(recurse _ _ _ _ _ D IH hidden small).
Qed.

Theorem deduct S (supply:access S):Rules.branch(Walk.setup S)conversion.
Proof.
 intros G p a w services six head bounds old raw IH fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p S)))in services.
 pose proof(and_left _ _ _ services)as F;rewrite fixed_sub in F.
 assert(D:packet G p a w)by exact(F,req,old,fit).
 change(derives G(output p a w)).
 eapply(supply G p a w _ (and_right _ _ _ services)D).
 intros J f m C z hidden;rewrite out_ren.
 exact(at_site _ _ _ _ _ _ (move _ _ _ _ _ _ m D)hidden(ih_ren G J p a f m(IH 0 _ eq_refl))).
Qed.
Print Assumptions deduct.
