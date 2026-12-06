(** Monotone copies preserve the callee's two distinct physical rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticPositiveMonotonicity ArithmeticScopeWeakening ArithmeticScopeConstructors
 ArithmeticNumericConstructors ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptDegreeDescent Require DegreeCaps CapPrices.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptProbeSeed Require Export SeedRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ap:=TypingProgram.ap.
Local Abbreviation vproof:=(TypingProgram.node CVar[nc 0]).
Local Abbreviation fresh:=ProbeRaw.fresh.
Lemma cap_copy G W R V D U P X B s h k (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (old:derives G(DegreeCaps.table V W R D))(new:derives G(DegreeCaps.table X U P B))
 (ww:derives G(Le W U))(vv:derives G(Le V X))(cap:derives G(DegreeCaps.cap V D s h k k)):
 derives G(DegreeCaps.cap X B s h k k).
Proof.
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ cap)|apply ArithmeticSuccessorDeductions.successor_monotone,vv]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|exact(and_left _ _ _ cap)|exact(and_right _ _ _ cap)].
 exact(ArithmeticRelativeModelCarrier.included_models _ DegreeCaps.program V X R(Succ W)P(Succ U)D B vv
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ ww)(ArithmeticModelCarrier.original_included _ W U R P ww raw dst)old new).
Qed.
Lemma label_copy G L K Y J c h (old:derives G(CertificateLabels.model L K))(new:derives G(CertificateLabels.model Y J))
 (ll:derives G(Le L Y))(row:derives G(CertificateLabels.row L K c h)):derives G(CertificateLabels.row Y J c h).
Proof.
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ row)|apply ArithmeticSuccessorDeductions.successor_monotone,ll]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
 eapply(ArithmeticRelativeModelCarrier.included_models _ CertificateLabels.program L Y Zero Zero Zero Zero K J);
 [exact ll|apply reflexive|unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact old|exact new].
Qed.
Ltac list_bounds:=apply small;intros j len;cbn [length] in len;
 repeat first[solve[exfalso;lia]|destruct j as [|j];[solve[assumption|apply zero]|]].
Lemma scoped G z W R U P t (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (wide:derives G(Le W U))(space:fit G U(floor z))(tb:fit G z t)(old:derives G(fact R(Succ W)Scope[Zero;t])):
 derives G(fact P(Succ U)Scope[one;ap t fresh]).
Proof.
 destruct(symbols G z)as [[[idx fr] univ] vpf].
 assert(tloc:fit G(local z)t)by(apply valid,tb).
 assert(oloc:fit G(local z)one).
 { change(derives G(Le(subst_term(fun _=>Zero)one)(Workspace.price z)));apply Workspace.pay;[vm_compute;lia|intro;apply zero]. }
 assert(appfit:fit G(local z)(ap t fresh))by(apply SeedRoom.app,tb).
 assert(guard:forall op xs,length xs<=4->Workspace.small G(regs xs)(local z)->fit G U(invoke op xs)).
 { intros op xs len sm;eapply transitive;[exact(head G z op xs len sm)|exact space]. }
 eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ one _ _ dst).
 - eapply ArithmeticScopeWeakening.scope_weaken;[exact dst|apply zero|exact(ArithmeticModelCarrier.original_fact _ W U R P _ _ wide raw dst old)|].
   apply guard;[cbn;lia|list_bounds].
 - eapply(ArithmeticScopeConstructors.leaf _ true _ _ one (nc 0)Zero dst).
   + apply ArithmeticNumericConstructors.zero;[exact dst|apply guard;[cbn;lia|list_bounds]].
   + apply reflexive.
   + apply guard;[cbn;lia|list_bounds].
 - apply guard;[cbn;lia|list_bounds].
Qed.
Lemma capped G z U P X B s h k (M:derives G(DegreeCaps.table X U P B))(space:fit G X(floor z))
 (sb:fit G z s)(hb:fit G z h)(kb:fit G z k)(old:derives G(DegreeCaps.cap X B s h k k)):
 derives G(DegreeCaps.cap X B(ap s fresh)(ap h fresh)k k).
Proof.
 destruct(symbols G z)as [[[idx fr] univ] vpf].
 assert(st:fit G(local z)s)by(apply valid,sb). assert(ht:fit G(local z)h)by(apply valid,hb).
 assert(kt:fit G(local z)k)by(apply valid,kb).
 pose(a:=regs[Zero;k;nc 0]).
 assert(arg:derives G(DegreeCaps.cap X B fresh fresh Zero k)).
 { eapply(CapPrices.funded _ X U P B DegreeCaps.var_node a (local z) M);
   [unfold a;list_bounds|exact space|exact tt|exact tt|apply eq_reflexivity]. }
 pose(v:=regs[k;k;s;fresh;h;fresh;Zero]).
 eapply(CapPrices.funded _ X U P B DegreeCaps.app_node v (local z) M);
 [unfold v;list_bounds|exact space|exact(old,(arg,tt))|exact tt|apply eq_reflexivity].
Qed.
Lemma labelled G z Y J c s h (M:derives G(CertificateLabels.model Y J))(space:fit G Y(floor z))
 (cb:fit G z c)(sb:fit G z s)(hb:fit G z h)(old:derives G(CertificateLabels.row Y J c h)):
 derives G(CertificateLabels.row Y J(ProbeApplication.certificate c s)(ap h fresh)).
Proof.
 destruct(symbols G z)as [[[idx fr] univ] vpf].
 assert(ct:fit G(local z)c)by(apply valid,cb). assert(st:fit G(local z)s)by(apply valid,sb).
 assert(ht:fit G(local z)h)by(apply valid,hb).
 assert(cc:fit G(local z)(ProbeApplication.certificate c s))by(apply cert;assumption).
 assert(ah:fit G(local z)(ap h fresh))by(apply SeedRoom.app,hb).
 assert(guard:forall xs,length xs<=4->Workspace.small G(regs xs)(local z)->fit G Y(invoke Tree xs)).
 { intros xs len sm;eapply transitive;[exact(head G z _ xs len sm)|exact space]. }
 assert(arg:derives G(CertificateLabels.row Y J vproof fresh)) by
 (apply CertificateLabels.var_row;[exact M|apply guard;[cbn;lia|list_bounds]]).
 pose(a:=regs[nc 0;nc 0;ProbeRaw.U;fresh;s;fresh;c;vproof;h;fresh]).
 apply(CertificateLabels.install _ Y J SubjectTags.application_case a M).
 - assert(all:Workspace.small G a(local z))by(unfold a;list_bounds).
   intros j _;eapply transitive;[apply all|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact space]].
 - apply and_intro;[exact old|apply and_intro;[exact arg|apply eq_reflexivity]].
 - change(fit G Y(invoke Tree[ProbeApplication.certificate c s;ap h fresh])).
   apply guard;[cbn;lia|list_bounds].
Qed.
Print Assumptions cap_copy.
Print Assumptions label_copy.
Print Assumptions scoped.
Print Assumptions capped.
Print Assumptions labelled.
