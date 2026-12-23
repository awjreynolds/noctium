// Stop the process on any outgoing connection, so a startup check cannot reach a network.
import dgram from 'node:dgram'
import net from 'node:net'

function refuse() {
  console.error('Refused network connection')
  process.exit(97)
}
net.Socket.prototype.connect = refuse
dgram.Socket.prototype.send = refuse
dgram.Socket.prototype.connect = refuse
