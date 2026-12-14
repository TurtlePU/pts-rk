(** The actual callee's ReadN certificate survives its entire residual
    weak-head path. The count is paid by the readback script itself. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHereditaryNormalSetup
 ArithmeticCountedModelCarrier ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticHeadPathReadbackSyntax ArithmeticHeadPathReadback ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticFusedZeroSelection ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticGuardedHeadStorePath ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticFusedSymbolicResidualProduct ArithmeticFusedHigherFiringInterface.
Module ArithmeticFusedHigherCalleeRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R (Succ W)T(Succ N)).
Local Abbreviation head N T P H:=(ArithmeticHeadPathProgram.model P T (Succ N)H). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation result:=ArithmeticHeadPathReadbackSyntax.result. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation pi:=(binary TPi).
Local Ltac lift m a law:=let h:=fresh in pose proof (m _ a) as h;rewrite law in h;exact h.
Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Definition into G Q W R N T P H n t j u d z (mq:derives G (conditions Q))
 (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (bw:derives G (Le W (syntax_bound Q)))(bn:derives G (Le N (normal_bound Q)))
 (path:derives G (hp P H n t j u))(script:derives G (read Q n t d z)):
 derives G (result (normal_bound Q)(normal_table Q)n u j d z).
Proof.
 eapply ex_elim;[exact (ArithmeticHeadPathProgram.exists_model G P (normal_table Q)(Succ(normal_bound Q)))|].
 match goal with |-derives (?F::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);pose (fresh0:=and_right _ _ _ (here J F)) end.
 pose proof (m _ mq) as q;rewrite conditions_rename in q. pose proof (m _ mr) as r;rewrite model_rename in r.
 pose proof (m _ mn) as a;rewrite ArithmeticNormalizedFacts.model_rename in a. pose proof (m _ mh) as h;rewrite ArithmeticHeadPathProgram.model_rename in h.
 pose proof (m _ path) as run;rewrite ArithmeticHeadPathProgram.fact_rename in run.
 pose proof (m _ script) as read0;rewrite ArithmeticTypedSourcePackets.read_rename in read0.
 pose (Q0:=rename_parameters S Q).
 pose (old:=ArithmeticModelCarrier.original_included _ _ _ _ _ (m _ bw)r(original_model _ Q0 q)).
 pose (incl:=ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program (rn S N)(normal_bound Q0)(rn S R)(Succ(rn S W))(syntax_table Q0)(Succ(syntax_bound Q0))
  (rn S T)(normal_table Q0)(m _ bn)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ bw))old a (normal_model _ Q0 q)).
 pose (path0:=ArithmeticCountedModelCarrier.head _ (rn S P)(rn S H)(rn S N)(rn S T)(rn S P)(Var 0)(normal_bound Q0)(normal_table Q0)
   (rn S n)(rn S t)(rn S j)(rn S u)(reflexive _ _)(m _ bn)incl h fresh0 run).
 unfold shift_formula;rewrite ArithmeticHeadPathReadbackSyntax.result_rename.
 exact (ArithmeticHeadPathReadback.forward _ (rn S P)(Var 0)(normal_bound Q0)(normal_table Q0)(syntax_bound Q0)(syntax_table Q0)
   (rn S j)(rn S n)(rn S t)(rn S u)(rn S d)(rn S z)(original_model _ Q0 q)(normal_model _ Q0 q) fresh0 path0 read0).
Qed.
Definition forward G Q W R N T P H n t j u d z Z (mq:derives G (conditions Q))
 (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (path:derives G (hp P H n t j u))(script:derives G (read Q n t d z))
 (go:forall J f Y k,mv G J f->derives J (conditions Y)->derives J (inc (rename_parameters f Q)Y)->
  derives J (Le (Add(rn f j)k)(rn f d))->derives J (read Y (rn f n)(rn f u)k(rn f z))->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (fields:=[W;N;syntax_bound Q;normal_bound Q]);pose (limit:=ArithmeticFusedZeroSelection.sum fields).
 eapply (ArithmeticSourceModelWitnesses.with_model G limit);intros J f r a b c m _ _ _ _ model0.
 pose (Y:=ArithmeticTypedModelSyntax.instance (rn f limit)r a b c).
 assert (pay:forall x,ArithmeticFusedZeroSelection.position x fields->derives J (Le(rn f x)(rn f limit))) by
  (intros x p;exact (m _ (ArithmeticFusedZeroSelection.component G fields x p))).
 assert (bound:forall x,ArithmeticFusedZeroSelection.position x fields->
    (derives J (Le(rn f x)(syntax_bound Y))*derives J (Le(rn f x)(normal_bound Y)))%type)
  by (intros x p;split;eapply transitive;[exact (pay x p)|apply ArithmeticTypedModelSyntax.syntax_cover|exact (pay x p)|apply ArithmeticTypedModelSyntax.normal_cover]).
 pose proof (m _ mq) as m0;rewrite conditions_rename in m0.
 assert (move:derives J (inc (rename_parameters f Q)Y)).
 { unfold inc;repeat first [apply ArithmeticTypedSourceTransfer.joint;first [exact m0|exact model0]|apply and_intro|
     exact (fst (bound (syntax_bound Q) ltac:(member fields)))|exact (snd (bound (normal_bound Q) ltac:(member fields)))]. }
 pose proof (m _ script) as scr;rewrite ArithmeticTypedSourcePackets.read_rename in scr.
 pose (fwd:=into J Y (rn f W)(rn f R)(rn f N)(rn f T)(rn f P)(rn f H)(rn f n)(rn f t)(rn f j)(rn f u)(rn f d)(rn f z)model0
   ltac:(lift m mr model_rename) ltac:(lift m mn ArithmeticNormalizedFacts.model_rename) ltac:(lift m mh ArithmeticHeadPathProgram.model_rename)
   (fst(bound W ltac:(member fields)))(snd(bound N ltac:(member fields)))ltac:(lift m path ArithmeticHeadPathProgram.fact_rename)
   (ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ move scr)).
 eapply ex_elim;[exact fwd|].
 match goal with |-derives (?F::?D) _=>pose (m1:=ArithmeticSourceModelWitnesses.under_binder J F);pose (s0:=and_right _ _ _ (here D F));pose (K0:=F::D) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (m1 _ move) as incl;rewrite ArithmeticTypedSourceTransfer.includes_rename in incl.
 change (derives K0 (inc (rename_parameters S (rename_parameters f Q))(rename_parameters S Y))) in incl.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in incl.
 eapply (go _ (fun i=>S(f i))(rename_parameters S Y)(Var 0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1));
 [lift m1 model0 conditions_rename|exact incl| |].
 - pose proof (and_left _ _ _ s0) as pr;change (derives K0 (Le(Add(rn S(rn f j))(Var 0))(rn S(rn f d)))) in pr;rewrite !rename_term_comp in pr;exact pr.
 - pose proof (and_right _ _ _ s0) as r0;change (derives K0 (read (rename_parameters S Y)(rn S(rn f n))(rn S(rn f u))(Var 0)(rn S(rn f z)))) in r0;rewrite !rename_term_comp in r0;exact r0.
Qed.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Definition components G Q W R N T P H n t j A B d z Z (mq:derives G (conditions Q))
 (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (path:derives G (hp P H n t j (pi A B)))(script:derives G (read Q n t d z))
 (go:forall J f Y k da db a b,mv G J f->derives J (conditions Y)->derives J (inc (rename_parameters f Q)Y)->
   derives J (Le(Add(rn f j)k)(rn f d))->derives J (Eq k (ArithmeticCapturedBinderRead.script false da db))->
   derives J (Eq (rn f z)(pi a b))->derives J (read Y (rn f n)(rn f A)da a)->
   derives J (read Y (Succ(rn f n))(rn f B)db b)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (forward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq mr mn mh path script).
 intros J f Y k m my iq cost rd;rewrite binary_rename in rd.
 eapply (ArithmeticCapturedBinderRead.product _ _ _ _ _ _ _ _ my rd).
 intros K g da db a b more eq shape ra rb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (more _ iq) as iq0;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticCapturedBetaEndpoint.model_comp in iq0.
 pose proof (more _ cost) as c0;cbn [rename_formula rename_term] in c0;rewrite !rename_term_comp in c0.
 cbn [rename_formula] in eq;rewrite rename_term_comp in eq;repeat rewrite rename_term_comp in ra,rb.
 exact (go K _ (rename_parameters g Y)(rn g k)da db a b (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)ltac:(lift more my conditions_rename)iq0 c0 shape eq ra rb).
Qed.
Theorem at_head G Q n old new A B h d z Z (mq:derives G (conditions Q))(site:exposed G n old new A B h)(script:derives G (read Q n new d z))
 (go:forall J f Y k da db a b,mv G J f->derives J (conditions Y)->derives J (inc (rename_parameters f Q)Y)->
   derives J (Le(Add(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))k)(rn f d))->
   derives J (Eq k (ArithmeticCapturedBinderRead.script false da db))->derives J (Eq (rn f z)(pi a b))->
   derives J (read Y (rn f n)(rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))da a)->
   derives J (read Y (Succ(rn f n))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))db b)->
   derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct site as [W N C E R T H S m l b c i j bd oh f g left right head0 path joint e0 e1].
 destruct path as [B0 S0 V D N0 T0 P0 H0 mr ms mn mh count dev trace].
 exact (components _ Q B0 S0 N0 T0 P0 H0 n new head0 left right d z Z mq mr mn mh trace script go).
Qed.
End ArithmeticFusedHigherCalleeRead.
Print Assumptions ArithmeticFusedHigherCalleeRead.forward.
Print Assumptions ArithmeticFusedHigherCalleeRead.at_head.
