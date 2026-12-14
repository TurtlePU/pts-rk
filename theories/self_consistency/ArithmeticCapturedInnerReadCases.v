(** Recover the three actual paths of the read of a substituted application, with ordinary child reads and the smaller continuation in the original checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticReadbackConstructors ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticReadbackFunctionSyntax ArithmeticRigidReadback
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticTypedSourcePackets.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedInnerApplication ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticCapturedLowerEntry ArithmeticParallelPassBounds.
Module ArithmeticCapturedInnerReadCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation range Q:=(Succ(normal_bound Q)).
Local Abbreviation dim Q:=(Succ(syntax_bound Q)).
Local Abbreviation app:=(binary TApp).
Local Abbreviation nfact Q op xs:=(ArithmeticNormalizedFacts.fact (normal_table Q)(range Q) op xs).
Local Abbreviation branch:=ArithmeticRelativeHornCases.branch.
Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument.
Local Abbreviation rec:=ArithmeticRelativeHornArguments.recursive_premise.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation nw Q t h v:=(nfact Q WeakTarget [t;h;v]).
Local Abbreviation sub Q a b x:=(ArithmeticCheckerFacts.fact (syntax_table Q)(dim Q) Substitute [Zero;a;b;x]).
Local Abbreviation wrap:=ArithmeticCapturedApplicationRead.wrap.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pack vals:=(fun i=>nth i vals Zero).
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation fr:=ArithmeticCapturedInnerApplication.frame.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Inductive path:=Neutral|Beta|Left.
Definition result kind Q n F a h u (p:nat->term):=match kind with
|Neutral=>And (Eq u(app(p 3)(p 4)))(And (Eq h(wrap(p 0)(p 1)))
 (And (read Q n F (unary CVar(p 0))(p 3))(read Q n a (p 1)(p 4))))
|Beta=>And (Eq h(binary CConversion (p 0)(p 1)))(And (Le (Succ(p 1)) h)
 (And (Eq F(lam(p 2)(p 3)))(And (Eq (p 0)(binary SContract (p 5)(p 6)))(And (sub Q a (p 3)(p 4))(read Q n (p 4)(p 1) u)))))
|Left=>And (Eq h(binary CConversion (p 0)(p 1)))(And (Le (Succ(p 1)) h)(And (Eq (p 0)(unary SAppLeft(p 2)))
 (And (nfact Q WeakTarget [n;F;p 2;p 3])(read Q n (app(p 3) a)(p 1) u))))
end.
Definition cases G Q n F a h u X:=forall J f kind p,move G J f->
 derives J (result kind (rename_parameters f Q)(rn f n)(rn f F)(rn f a)(rn f h)(rn f u) p)->derives J (rename_formula f X).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Theorem trace G Q n F a h u X (M:derives G (conditions Q))(R:derives G (read Q n (app F a) h u))(use:cases G Q n F a h u X):derives G X.
Proof.
 eapply (ArithmeticCapturedApplicationRead.observe G Q n F a h u X M R).
 - intros J f dh dk U V m et ed rf ra;pose proof (m _ R) as r;rewrite ArithmeticTypedSourcePackets.read_rename,binary_rename in r.
   assert (r0:derives J (read (rename_parameters f Q)(rn f n)(app (rn f F)(rn f a))(wrap dh dk)(app U V))) by (eapply ArithmeticFactTransport.transport;[|exact r];eqs).
   pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (ArithmeticCapturedApplicationRead.normal_head _ _ _ _ _ _ _ _ _ mq r0 rf) as head.
   eapply (use J f Neutral (pack [dh;dk;Zero;U;V]) m);cbn [result nth];repeat first [exact et|exact ed|exact head|exact ra|apply and_intro].
 - intros J f w d t m eq weak tail;pose proof (m _ M) as mq;rewrite conditions_rename in mq.
   eapply (ArithmeticCapturedWeakApplication.project J (rename_parameters f Q)(rn f n)(rn f F)(rn f a) w t _ mq weak).
   + intros K g A b sw sk mg ef ew rs;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     pose proof (mg _ eq) as e;cbn [rename_formula] in e;rewrite binary_rename,ArithmeticEquality.rename_term_comp in e.
     pose proof (mg _ tail) as rt;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rt.
     rewrite ArithmeticEquality.rename_term_comp in ef;change (derives K (sub (rename_parameters g(rename_parameters f Q))(rn g(rn f a)) b (rn g t))) in rs;rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticEquality.rename_term_comp in rs.
     pose proof (ArithmeticCapturedApplicationRead.smaller _ _ _ _ e) as small.
     eapply (use K (fun i=>g(f i)) Beta (pack [rn g w;rn g d;A;b;rn g t;sw;sk]) (join _ _ _ _ _ m mg));
       cbn [result nth];repeat first [exact e|exact ef|exact ew|exact rs|exact rt|get small|apply and_intro].
   + intros K g h0 U mg ew et ws;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     pose proof (mg _ eq) as e;cbn [rename_formula] in e;rewrite binary_rename,ArithmeticEquality.rename_term_comp in e.
     pose proof (mg _ tail) as rt;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rt.
     rewrite ArithmeticEquality.rename_term_comp in et;change (derives K (nfact (rename_parameters g(rename_parameters f Q)) WeakTarget [rn g(rn f n);rn g(rn f F);h0;U])) in ws;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in ws.
     pose proof (ArithmeticCapturedApplicationRead.smaller _ _ _ _ e) as small.
     assert (r2:derives K (read (rename_parameters (fun i=>g(f i)) Q)(rn (fun i=>g(f i)) n)(app U (rn (fun i=>g(f i)) a))(rn g d)(rn (fun i=>g(f i)) u))) by (eapply ArithmeticFactTransport.transport;[|exact rt];eqs).
     eapply (use K (fun i=>g(f i)) Left (pack [rn g w;rn g d;h0;U]) (join _ _ _ _ _ m mg));
       cbn [result nth];repeat first [exact e|exact ew|exact ws|exact r2|get small|apply and_intro].

Qed.
Definition branches G Q s b x h y j F a X:=forall J f kind p q fr0 ar,move G J f->
 derives J (row (rename_parameters f Q)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j))->
 derives J (fr (rename_parameters f Q)(act f s)(rn f F)(rn f a)(rn f x) fr0 ar p)->
 derives J (result kind (rename_parameters f Q)(rn f(s 0)) fr0 ar (rn f h)(rn f(s 5)) q)->derives J (rename_formula f X).
Theorem observe G Q s b x h y j F a X (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(E:derives G (Eq b(app F a)))
 (use:branches G Q s b x h y j F a X):derives G X.
Proof.
 eapply (ArithmeticCapturedInnerApplication.original G Q s b x h y j F a X M R E).
 intros J f p F0 a0 m frame;pose proof (m _ R) as row0;rewrite ArithmeticCapturedLowerEntry.row_ren in row0.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 assert (r1:derives J (read (rename_parameters f Q)(rn f(s 0))(rn f x)(rn f h)(rn f(s 5)))) by near row0.
 assert (r0:derives J (read (rename_parameters f Q)(rn f(s 0))(app F0 a0)(rn f h)(rn f(s 5)))).
 { eapply ArithmeticFactTransport.transport;[|exact r1];split;[apply eq_reflexivity|split;[get frame|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply (trace J (rename_parameters f Q)(rn f(s 0)) F0 a0 (rn f h)(rn f(s 5)) _ mq r0).
 intros K g kind q mg path0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg).
 pose proof (mg _ frame) as fr0;rewrite ArithmeticCapturedInnerApplication.frame_ren,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in fr0.
 eapply (use K fg kind (act g p) q (rn g F0)(rn g a0) mv);[pose proof (mv _ R) as r;rewrite ArithmeticCapturedLowerEntry.row_ren in r;exact r| |].
 - unfold ArithmeticCapturedInnerApplication.frame,act,ArithmeticParallelPassBounds.acted in fr0|-*;repeat rewrite ArithmeticEquality.rename_term_comp in fr0;exact fr0.
 - rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in path0;exact path0.
Qed.
End ArithmeticCapturedInnerReadCases.
Print Assumptions ArithmeticCapturedInnerReadCases.observe.
