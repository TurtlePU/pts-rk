From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU PRAMNames Intervals ClosedTarget CompactRecords RAMPlacement RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFileRows RadixOrdinaryFileExpr RadixOrdinaryFileGuard.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryFileRun RadixOrdinaryBackend.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition width w:=S(S(S w)).
Definition field w:=S(S(width w)).
Definition ts x lib:=RadixOrdinaryLookup.trees lib x.
Definition aliases w x lib:=RadixOrdinaryDirectory.database(width w)x lib.
Definition positions w x lib rs:=RadixPositionTable.position_db(field w)rs(ts x lib).
Record point xs lib x w:=Point {bits:list bool;denotation:ClosedTarget.tree;full:length bits=w;place_ok:RadixOrdinaryLookup.operand xs lib x(number bits)denotation}.
Arguments bits {_ _ _ _} _.
Arguments denotation {_ _ _ _} _.
Definition maintains xs w lib x m rs ids synth:=RadixOperandForest.logical x=library_node lib /\placed xs 0(RadixOperandForest.logical x) /\RadixArgumentLayout.legal_file lib /\2*RadixOrdinaryForest.count x<=2^(width w) /\standard w(field w)(ts x lib)m rs ids synth.
Lemma tables {U:Set} w b lib x m rs ids synth:let k:=width w in let f:=field w in let trees:=ts x lib in
 RadixOperandForest.logical x=library_node lib->RadixBackendSyntax.width_ok b(@RadixOperandForest.drawing U x)->RadixArgumentLayout.legal_file lib->b<k->2*RadixOrdinaryForest.count x<=2^k->
 RadixInternKeys.valid f m rs->RadixOrdinaryLookup.faithful trees f rs ids->RadixOrdinaryLookup.exact_names trees ids->RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f trees)synth->standard w f trees m rs ids synth.
Proof. intros k f trees E Width Legal Gap Fit G Align Exact Reg;assert(Two:2<=k)by(unfold k,width;lia);pose proof(@RadixOrdinaryBackend.clean_words U k b lib x E Width Legal Gap Two)as Safe;
 assert(Size:S(length(RadixInternBank.source trees))<=2*RadixOrdinaryForest.count x)by(unfold trees,ts,RadixOrdinaryLookup.trees;rewrite RadixOrdinaryNames.spelled,RadixArgumentLayout.text_length;apply RadixOrdinaryBudget.capacity,E);
 assert(Room:room f trees)by(unfold room,f,field;fold k;cbn[Nat.pow];lia);
 split;[exact Safe|];split;[exact Room|];split;[exact G|];split;[exact Align|];split;[exact Exact|];split;[exact Reg|];split;[apply RadixOrdinaryRecords.width|];
 split;[unfold RadixOrdinaryRecords.bank;rewrite length_map,count;unfold room in Room;lia|unfold f,field,width;lia]. Qed.
Definition realizes xs lib x w rs (a:point xs lib x w)r:=digits w(address r)=bits a /\meaning r=denotation a /\located(ts x lib)r /\present w(field w)(aliases w x lib)(positions w x lib rs)rs r.
Lemma point_lookup xs lib x w m rs ids synth(a:point xs lib x w):maintains xs w lib x m rs ids synth->exists r,@realizes xs lib x w rs a r.
Proof. intros[E[F[L[C[Sa[R[G[A[N Sh]]]]]]]]];destruct a as[p y P Y];cbn[bits denotation place_ok]in *;assert(B:number p<2^w)by(rewrite <-P;apply word_range);
 destruct(@RadixOrdinaryFileRows.resolve xs w lib x rs m ids(number p)y E F L C B Sa(enough R)G A Y)as[j [At[Id Live]]];exists(Ref(number p)j y);split;[change(digits w(number p)=p);apply RadixRAMTrie.digits_unique;[now rewrite digits_length|now rewrite digits_number]|split;[reflexivity|split;[eapply nth_error_In;exact At|exact Live]]]. Qed.
Inductive operand_source(X:Set):=Displace(local:bool)(j:list bool)(a:X)|Compose(a b:X)|Apply(a v:X)|Erase(a:X)(spare:list bool).
Arguments Displace {_}. Arguments Compose {_}. Arguments Apply {_}. Arguments Erase {_}.
Definition arg_kind {X:Set}(s:operand_source X):=match s with Displace true _ _=>RadixOrdinaryJob.Local|Displace false _ _=>RadixOrdinaryJob.Global|Compose _ _=>RadixOrdinaryJob.Product|Apply _ _=>RadixOrdinaryJob.Applied|Erase _ _=>RadixOrdinaryJob.Erased end.
Definition fields {X:Set}(get:X->list bool)(s:operand_source X):=match s with Displace _ j a=>(j,get a)|Compose a b|Apply a b=>(get a,get b)|Erase a spare=>(get a,spare)end.
Definition meaning_of {X:Set}(get:X->ClosedTarget.tree)(s:operand_source X):=match s with Displace _ j a=>ClosedTarget.lift(number j)0(get a)|Compose a b=>ClosedTarget.node prod_tag(get a)(get b)|Apply a v=>ClosedTarget.substitute 0(get v)(get a)|Erase a _=>get a end.
Definition target_of {X:Set}(get:X->ClosedTarget.tree)(s:RadixOrdinaryJob.target X):=match s with RadixOrdinaryJob.At a=>get a|RadixOrdinaryJob.Pair a b=>ClosedTarget.node prod_tag(get a)(get b)end.
Definition wire_target {U X:Set}(get:X->list bool)(a:RadixOrdinaryJob.target X):=match a with RadixOrdinaryJob.At a=>node(RadixOrdinaryJobHost.Ord RadixOrdinaryJob.Raw)[@RadixOrdinaryPiSteps.word U(get a)]|RadixOrdinaryJob.Pair a b=>node(RadixOrdinaryJobHost.Ord RadixOrdinaryJob.Virtual)[RadixOrdinaryPiSteps.word(get a);RadixOrdinaryPiSteps.word(get b)]end.
Definition invoke {U X:Set}(get:X->list bool)(s:operand_source X)(d:RadixOrdinaryJob.target X) synth t z(o:term RadixOrdinaryJobHost.label U):=let '(a,b):=fields get s in equation(node(RadixOrdinaryJobHost.Ord(RadixOrdinaryJob.Source(arg_kind s)))[RadixOrdinaryPiSteps.word a;RadixOrdinaryPiSteps.word b])(node(RadixOrdinaryJobHost.Ord RadixOrdinaryJob.Start)[wire_target get d;RadixOrdinaryPiSteps.store synth;RadixOrdinaryPiSteps.store t;RadixOrdinaryPiSteps.store z;o]).
Definition sized {X:Set} w(s:operand_source X):=match s with Displace _ j _=>length j=w|Erase _ u=>length u<=w|_=>True end.
Definition is_quick {X:Set}(get:X->ClosedTarget.tree)(s:operand_source X)(d:RadixOrdinaryJob.target X):=match s,d with Compose _ _,RadixOrdinaryJob.At _|Erase _ _,RadixOrdinaryJob.At _=>true|Displace _ _ _,RadixOrdinaryJob.At x=>RadixArgumentSites.flag(AdaptiveMarker.embed(get x))|_,_=>false end.
Definition rate {X:Set} w(get:X->ClosedTarget.tree)(s:operand_source X)(d:RadixOrdinaryJob.target X):=if is_quick get s d then (12*100)*(w+1)else (100*100)*(S(ClosedTarget.size(target_of get d)))*(w+1).
Section File.
Variables (xs:list Framing.record)(lib:CompactMachine.library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rs:list RadixInternKeys.row)(ids:list(list bool))(synth:RadixRAMTrie.trie).
Let X:=point xs lib x w.
Let f:=field w. Let trees:=ts x lib. Let orig:=aliases w x lib. Let z:=positions w x lib rs.
Hypothesis live:maintains xs w lib x m rs ids synth.
Definition picked d b:=match d,b with RadixOrdinaryJob.At q,At a=>@realizes xs lib x w rs q a|RadixOrdinaryJob.Pair q r,Pi a b=>@realizes xs lib x w rs q a /\@realizes xs lib x w rs r b|_,_=>False end.
Lemma pick_target(d:RadixOrdinaryJob.target X):exists b,picked d b.
Proof. destruct d as[q|q r];destruct(@point_lookup xs lib x w m rs ids synth q live)as[a A];[exists(At a);exact A|destruct(@point_lookup xs lib x w m rs ids synth r live)as[b B];exists(Pi a b);exact(conj A B)]. Qed.
Definition sourced (j:operand_source X)s:=match j,s with Displace k v a,Shift l y b=>k=l /\v=y /\@realizes xs lib x w rs a b|Compose a b,Product c d|Apply a b,Applied c d=>@realizes xs lib x w rs a c /\@realizes xs lib x w rs b d|Erase a r,Literal b q=>r=q /\@realizes xs lib x w rs a b|_,_=>False end.
Lemma pick_source(j:operand_source X):exists s,sourced j s.
Proof. destruct j as[b j q|q r|q r|q u];destruct(@point_lookup xs lib x w m rs ids synth q live)as[a A];[exists(Shift b j a);exact(conj eq_refl(conj eq_refl A))|destruct(@point_lookup xs lib x w m rs ids synth r live)as[b B];exists(Product a b);exact(conj A B)|destruct(@point_lookup xs lib x w m rs ids synth r live)as[b B];exists(Applied a b);exact(conj A B)|exists(Literal a u);exact(conj eq_refl A)]. Qed.
Lemma requested (j:operand_source X) s:sized w j->sourced j s->references trees w s /\RadixOrdinaryStageRun.good w f orig z(physical w f rs s) /\fields bits j=(RadixOrdinaryDispatchRun.first_word(physical w f rs s),RadixOrdinaryDispatchRun.second_word(physical w f rs s)) /\arg_kind j=RadixOrdinaryDispatchRun.code(physical w f rs s) /\meaning_of denotation j=has_type s.
Proof. destruct j as[l j q|q r|q r|q u],s as[k v a|a b|a b|a y];cbn[sourced];try contradiction;intro W;intros H;
 repeat match goal with H:_ /\ _|-_=>destruct H end;subst;
 cbn [references fields physical RadixOrdinaryDispatchRun.code RadixOrdinaryStageRun.good RadixOrdinaryStageRun.src RadixOrdinaryExprRun.valid RadixOrdinaryDispatchRun.first_word RadixOrdinaryDispatchRun.second_word RadixOrdinaryStageRun.first RadixOrdinaryStageRun.second RadixOrdinaryStageRun.descriptor arg_kind meaning_of has_type];
 unfold realizes in *;repeat match goal with H:_ /\ _|-_=>destruct H end;
 unfold present in *;cbn [row item RadixOrdinaryExprRun.raw];repeat split;try assumption;try congruence;
 repeat match goal with H:RadixOrdinaryExprRun.present _ _ _ _ _ |- _ => destruct H as[?[?[?[?[?[?[?[? ?]]]]]]]] end;assumption. Qed.
Lemma target_fields {U:Set}(d:RadixOrdinaryJob.target X)b:picked d b->locations trees b /\RadixOrdinaryExprRun.valid w f orig z(expr w f rs b) /\@wire_target U X bits d=RadixOrdinaryGuardHost.raw_target(expr w f rs b) /\target_of denotation d=value b.
Proof. destruct d as[q|q r],b as[a|a b];cbn[picked];try contradiction.
 - intros[Eq[Val[At Good]]];split;[exact At|];split;[exact Good|];split;[unfold wire_target;cbn[RadixOrdinaryGuardHost.raw_target expr row item RadixOrdinaryExprRun.raw];now rewrite Eq|exact(eq_sym Val)].
 - intros[[Eq[Val[At A]]][F[V[Here B]]]];split;[exact(conj At Here)|];split;[exact(conj A B)|];split;[unfold wire_target;cbn[RadixOrdinaryGuardHost.raw_target expr row item RadixOrdinaryExprRun.raw];now rewrite Eq,F|cbn[target_of value];congruence]. Qed.
Lemma lookup_kind(j:operand_source X)d s b:sourced j s->picked d b->is_quick denotation j d=quick s b.
Proof. destruct j,s,d,b;cbn [sourced picked];try contradiction;intros Src Tgt;try reflexivity;
 unfold realizes in *;repeat match goal with H:_ /\ _|-_=>destruct H end;cbn[is_quick quick];congruence. Qed.
Theorem raw_job {U:Set} (j:operand_source X)d(o:term RadixOrdinaryJobHost.label U):sized w j->exists yes n,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(invoke bits j d synth orig z o)n n(done_ yes synth orig z o) /\
 (yes=true<->meaning_of denotation j=target_of denotation d) /\n<=rate w denotation j d.
Proof. intro Size;destruct(pick_target d)as[b Back];destruct(pick_source j)as[s Front];
 destruct(@requested j s Size Front)as[Sin[Sgood[Field[Kind Law]]]];destruct(@target_fields U d b Back)as[Tin[Tgood[Tw Target]]];pose proof(@lookup_kind j d s b Front Back)as Q;
 destruct live as[_[_[_[_ Banks]]]];destruct(@RadixOrdinaryFileRun.job U w f trees m rs ids synth orig s b o Banks Sin Tin(conj Sgood Tgood))as[yes[n[Run[Ok Bound]]]];
 assert(Start:invoke bits j d synth orig z o=begun w f rs s b synth orig z o)by(unfold invoke,begun,RadixOrdinaryGuardHost.start;rewrite Field;cbv beta iota zeta;repeat first[reflexivity|exact Kind|exact Tw|progress f_equal]);
 exists yes,n;rewrite Start;split;[exact Run|];split;[now rewrite Law,Target|unfold rate;rewrite Q;assert(F:f=w+5)by(unfold f,field,width;lia);rewrite F in Bound;destruct(quick s b)eqn:How;[eapply Nat.le_trans;[exact Bound|apply RadixOrdinaryFileRun.cached_bound,How]|rewrite Target;eapply Nat.le_trans;[exact Bound|apply RadixOrdinaryFileRun.ordinary_bound]]]. Qed.
End File.
Print Assumptions raw_job.
