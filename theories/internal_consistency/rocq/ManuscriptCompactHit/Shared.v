(** Allocate the four common tables used at a firing application. A child
    may come from its own private raw, typing and label models. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticEquality ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank Room Supply.
From ManuscriptArithmeticPass Require DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveRouting Require HitTyping Settings RoundBudget Principal.
From ManuscriptCompactEntry Require Endpoint Packet.
From ManuscriptCompactHit Require Children Joint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition tables G V R H K F:Type:=(derives G(model V R(Succ V))*derives G(TypingProgram.model V R(Succ V)H)*
 derives G(CertificateLabels.model V K)*derives G(DegreeProgram.table V V R F))%type.
Lemma allocate G V Z (use:forall J f,moves G J f->forall R H K F,
 (forall t, In t[R;H;K;F]->le J t(Supply.price(rn f V)))->tables J(rn f V)R H K F->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Packet.with_tables G V);intros J f m P H K bp bh bk raw six labels.
 eapply(Supply.open_one Supply.passes J(rn f V)(rn f V)P);intros I g l F bf pass.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)(rn g P)(rn g H)(rn g K)F).
 - rewrite <-(rename_term_comp V g f).
   change(Install.fit I (Supply.price(rn g(rn f V)))[rn g P;rn g H;rn g K;F]).
   repeat apply Conversion.cons_fit;first[exact(l _ bp)|exact(l _ bh)|exact(l _ bk)|exact bf|apply Conversion.nil_fit].
 - rewrite <-rename_term_comp;repeat split;[| | |exact pass].
   + pose proof(l _ raw)as r;rewrite model_rename in r;exact r.
   + pose proof(l _ six)as r;rewrite TypingViews.model_ren in r;exact r.
   + pose proof(l _ labels)as r;rewrite Conversion.labels_ren in r;exact r.
Qed.
Local Lemma receive G J f(m:moves G J f) z W R V H LV LH P T M n D E c s h A g
 (models:derives G(Endpoint.input W R V H LV LH n D E c s h A g))
 (fit:Install.fit G(Children.key_bound z)[n;D;E;c;s;A;g])
 (raw:derives J(model(Children.width(rn f z))P(Succ(Children.width(rn f z)))))
 (six:derives J(TypingProgram.model(Children.width(rn f z))P(Succ(Children.width(rn f z)))T))
 (labels:derives J(CertificateLabels.model(Children.width(rn f z))M)):
 derives J(CertificateLabels.paired(Children.width(rn f z))M(Children.width(rn f z))T
  (rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f A)(rn f g)).
Proof.
 pose proof(m _ models)as site;rewrite Endpoint.input_ren in site.
 eapply Joint.recover;[exact raw|exact six|exact labels|exact site| |apply reflexive].
 pose(F:=fun i=>m _ (Install.at_field _ _ _ fit i)).
 assert(b:forall i,le J(rn f(nth i[n;D;E;c;s;A;g]Zero))(Children.key_bound(rn f z))).
 { intro i;unfold Children.key_bound;rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact(F i). }
 repeat apply Conversion.cons_fit;first[exact(b 0)|exact(b 1)|exact(b 2)|exact(b 3)|exact(b 4)|exact(b 5)|exact(b 6)|apply Conversion.nil_fit].
Qed.
Theorem at_hit G e a h v F L U N x y cf cu c W1 R1 V1 H1 L1 K1 W2 R2 V2 H2 L2 K2 ofn oarg Z
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fn:derives G(Endpoint.input W1 R1 V1 H1 L1 K1(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13)))
 (arg:derives G(Endpoint.input W2 R2 V2 H2 L2 K2(a 0)(a 1)(a 2)oarg U N(a 5)(a 11)))
 (fkey:le G ofn(Children.key_bound(e 20)))(ukey:le G oarg(Children.key_bound(e 20)))
 (use:forall J f,moves G J f->forall P H K PH,let B:=Children.width(rn f(e 20)) in
 Install.fit J(Supply.price B)[P;H;K;PH]->tables J B P H K PH->
 derives J(Joint.evidence B P H K PH (act f a)(Succ(rn f(e 4)))(rn f F)(rn f L)(rn f U)(rn f N)
 (rn f x)(rn f y)(rn f ofn)(rn f oarg))->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct site as [whole op val orig run opr argv fire].
 pose(fnfit:=Children.fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund op opr fkey).
 pose(argfit:=Children.fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund val argv ukey).
 pose(source:=Settings.raw G e base);pose(oldpass:=Settings.dest_pass G e base).
 pose(link:=Settings.copied _ _ base _ _ fire).
 pose(nums:=fun i code grade (at_i:nth_error _ i=Some(TypingProgram.number code grade))=>
  Settings.original _ _ base _ _ (orig i _ _ at_i)).
 pose(grade1:=nums 0 _ _ eq_refl);pose(grade2:=nums 1 _ _ eq_refl).
 assert(size:le G(e 2)(Children.width(e 20))).
 { eapply left_equality;[apply symmetry;exact(and_left _ _ _ fund)|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 eapply(allocate G(Children.width(e 20)));intros J f m P H K PH fee tab.
 unfold Children.width in fee,tab;rewrite ArithmeticTermTowerBounds.iterate_rename in fee,tab.
 apply(use J f m P H K PH fee tab);destruct tab as [[[raw six]labels]pass].
 pose proof(m _ source)as r;rewrite model_rename in r.
 pose proof(m _ oldpass)as d;rewrite PassRows.table_ren in d.
 pose proof(m _ size)as inc;cbn [rename_formula]in inc;unfold Children.width in inc;rewrite ArithmeticTermTowerBounds.iterate_rename in inc.
 pose(copy:=fun tag xs (q:derives J(fact(rn f(e 3))(Succ(rn f(e 2)))tag xs))=>
   ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc r raw q).
 apply and_intro.
 - eapply(Bank.copy_fact _ DegreeProgram.program);[exact inc|exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ inc)|
    exact(ArithmeticModelCarrier.original_included _ _ _ _ _ inc r raw)|exact d|exact pass|].
   pose proof(m _ link)as ln;rewrite fact_rename in ln;exact ln.
 - apply and_intro;[apply copy;pose proof(m _ grade1)as nu;rewrite fact_rename in nu;exact nu|].
   apply and_intro;[apply copy;pose proof(m _ grade2)as nu;rewrite fact_rename in nu;exact nu|];apply and_intro.
   + pose proof(receive _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn fnfit raw six labels)as ans;
     rewrite Principal.product_ren in ans;exact ans.
   + exact(receive _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ arg argfit raw six labels).
Qed.
Print Assumptions at_hit.
