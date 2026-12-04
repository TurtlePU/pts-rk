(** Compare the principal and caller families on one physical conversion
    spine. Only the two grade-code equalities leave the private comparator. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptConvertedOperator Require Path Spine.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPricedOperator Require Fields.
From ManuscriptFiringDomain Require Funding Firing Exposure Operand.
From ManuscriptProjectionCost Require Packet.
From ManuscriptHitGeneration Require Tables Family Report Retype.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation paired:=CertificateLabels.paired.
Local Abbreviation width:=Tables.width.
Definition data u v x y ac dc C D ic jc op arg F h :env:=fun i=>nth i[u;v;x;y;ac;dc;C;D;ic;jc;op;arg;F;h]Zero.
Definition call(e p a:env):=Report.fields(Tables.raw_width e)(p 0)(width e)(p 2)(p 3)(e 6)(e 7)(e 8)
 (a 0)(a 1)(a 2)(a 3)(a 7)(a 8)(a 9)(a 12).
Definition output e p a:=Report.packet(call e p a).
Lemma output_ren e p a f:rename_formula f(output e p a)=output(act f e)(act f p)(act f a).
Proof.
 unfold output;rewrite Report.packet_ren;unfold Report.packet.
 change(rn f(width e))with((mapped(rn f)(call e p a))2);unfold locals.
 replace ((mapped(rn f)(call e p a))2)with((call(act f e)(act f p)(act f a))2)by(symmetry;apply Tables.width_ren).
 f_equal;apply RoundLogic.call_ext;intro j;unfold mapped;f_equal;unfold call,Report.fields,acted;
 destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]]];cbn[nth];try reflexivity;
 first[apply Tables.raw_ren|apply Tables.width_ren|destruct j;reflexivity].
Qed.
Definition operator(e a:env):=paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)(a 10)(HeadGrade.subject e)(HeadGrade.label e)(prod(a 4)(a 5)(a 6)(a 7))(e 9).
Definition operand(e a:env):=paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)(a 11)(a 0)(a 1)(a 6)(a 8).
Definition cut(e:env)u b x:=fact(e 3)(Succ(e 2))Substitute[Zero;u;b;x].
Definition facts(e a:env):=And(operand e a)(And(fact(e 3)(Succ(e 2))Natural[a 4;a 8])
 (And(fact(e 3)(Succ(e 2))Natural[a 5;a 9])(And(cut e(a 0)(e 11)(a 2))(And(cut e(a 1)(e 14)(a 3))(Eq(a 12)(HeadGrade.subject e)))))).
Lemma operator_ren e a f:rename_formula f(operator e a)=operator(act f e)(act f a).
Proof. unfold operator;rewrite TypedCap.paired_ren,HeadGrade.label_ren,Body.prod_ren;unfold HeadGrade.subject,lam;
 rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma facts_ren e a f:rename_formula f(facts e a)=facts(act f e)(act f a).
Proof. unfold facts,operand,cut;cbn [rename_formula];rewrite TypedCap.paired_ren,!fact_rename;unfold HeadGrade.subject,lam;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma evidence_ren e c B T x y t f:rename_formula f(Path.evidence e c B T x y t)=
 Path.evidence(act f e)(rn f c)(rn f B)(rn f T)(rn f x)(rn f y)(rn f t).
Proof. unfold Path.evidence,Path.principal;cbn [rename_formula];rewrite !fact_rename;cbn[map];rewrite !Body.prod_ren;reflexivity. Qed.
Lemma tags G e c B a b C D x y t (M:derives G(Path.resources e))
 (ev:derives G(Path.evidence e c B(prod a b C D)x y t)):derives G(And(Eq(e 12)a)(Eq(e 13)b)).
Proof.
 eapply(Funding.projections G e _ M);intros J f m p q H K bank opening include.
 pose proof(m _ M)as mm;rewrite Path.resources_ren in mm;pose proof(m _ ev)as edge;rewrite evidence_ren,Body.prod_ren in edge.
 pose(proof:=Exposure.compare J(act f e)p q(rn f c)(rn f B)(rn f a)(rn f b)(rn f C)(rn f D)(rn f x)(rn f y)(rn f t)
  mm(Operand.projection bank)opening(Operand.include_raw bank)include edge).
 exact(and_intro _ _ _ (L _ _ _ proof)(L _ _ _(R _ _ _ proof))).
Qed.

Lemma compare G e p a B i j k x y t (M:derives G(Path.resources e))(bank:Tables.bank G e p)
 (actual:derives G(facts e a))(body0:derives G(Body.stored e(a 10)B i j k))
 (depth:derives G(Le(e 6)(Tables.seed e)))(key:derives G(Le(a 10)(Tables.seed e)))
 (caller:derives G(Le(prod(a 4)(a 5)(a 6)(a 7))(Tables.seed e)))(left:derives G(Le(Path.principal e B)(Tables.seed e)))
 (ev:derives G(Path.evidence e(a 10)B(prod(a 4)(a 5)(a 6)(a 7))x y t)):derives G(output e p a).
Proof.
 pose(q:=tags G e(a 10)B(a 4)(a 5)(a 6)(a 7)x y t M ev).
 pose(grades:=L _ _ _(R _ _ _ body0)).
 pose(num:=R _ _ _ actual);pose(dn:=L _ _ _ num);pose(cn:=L _ _ _(R _ _ _ num)).
 pose(di:=Firing.decoded _ _ _ _ _ _ _ (Tables.source bank)(L _ _ _ q)(L _ _ _ grades)dn).
 pose(dj:=Firing.decoded _ _ _ _ _ _ _ (Tables.source bank)(R _ _ _ q)(L _ _ _(R _ _ _ grades))cn).
 pose(arg:=Firing.grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ di(L _ _ _ actual)).
 pose(comp:=Fields.compare G e(a 10)B(a 4)(a 5)(a 6)(a 7)x y t(Tables.seed e)(Tables.raw_width e)(p 0)(Tables.stage e)(p 1)
  M(Tables.raw bank)(Tables.temporary bank)depth key left caller(reflexive _ _)(reflexive _ _)ev).
 assert(joined:derives G(Retype.joined(width e)(p 2)(p 3)(e 6)(e 7)(e 8)(a 0)(a 1)(e 10)B(a 7)i)).
 { eapply(GradeDispatch.either _ _ _ _ comp);intros J lift eq.
   - apply and_intro.
     + refine(Operand.retarget J(width e)(p 2)(p 3)(e 6)(e 7)(e 8)(a 11)(a 0)(a 1)(a 6)(e 10)i _ _).
       * eapply ArithmeticBinaryConstructors.binary_second with(tag:=TApp);
         exact(ArithmeticBinaryConstructors.binary_first _ TPi _ _ _ _ eq).
       * exact(lift _ (Tables.paired _ _ _ _ _ _ _ _ _ _ _ bank arg)).
     + exact(or_left _ _ _ (ArithmeticBinaryConstructors.binary_second _ TPi _ _ _ _ eq)).
   - assert(bk:Tables.bank J e p)by(destruct bank;constructor;apply lift;assumption).
     exact(Retype.from_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bk(lift _ arg)eq). }
 pose(body:=Tables.paired _ _ _ _ _ _ _ _ _ _ _ bank (R _ _ _(R _ _ _ body0))).
 pose(cuts:=R _ _ _(R _ _ _ num)).
 exact(Report.assemble G(call e p a)(e 10)(e 11)(e 14)B i j k body (L _ _ _ joined)
 (Tables.original _ _ _ _ _ bank(L _ _ _ cuts))(Tables.original _ _ _ _ _ bank(L _ _ _(R _ _ _ cuts)))di dj(R _ _ _ joined)(R _ _ _(R _ _ _ cuts))).
Qed.

Theorem from_head G e p a (M:derives G(Path.resources e))(bank:Tables.bank G e p)(op:derives G(operator e a))
 (actual:derives G(facts e a)):derives G(output e p a).
Proof.
 pose(ty:=L _ _ _ op);pose(small:=fst(fst(Tables.prices G e))).
 pose(r:=fun j=>transitive _ _ _ _(Workspace.field _ _ _ _ _ j ty)small).
 eapply(Spine.at_bound G e(a 10)(prod(a 4)(a 5)(a 6)(a 7))(Tables.seed e)_ M op(r 3)(r 5)).
 intros J f m B i j k x y t body left ev;rewrite output_ren.
 pose proof(m _ actual)as fa;rewrite facts_ren in fa.
 pose proof(m _ M)as mm;rewrite Path.resources_ren in mm;rewrite Body.prod_ren in ev.
 pose proof(m _ (r 5))as caller;change(derives J(Le(rn f(prod(a 4)(a 5)(a 6)(a 7)))(Tables.seed(act f e))))in caller;rewrite Body.prod_ren in caller.
 exact(compare J(act f e)(act f p)(act f a)B i j k x y t mm (Tables.move _ _ _ _ _ m bank)fa body(m _ (r 0))(m _ (r 3))caller left ev).
Qed.
Print Assumptions from_head.
